"""H1 v2: inspect a definite Horn certificate or generate a baseline witness."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import NamedTuple

LIMIT = 65536
NAME = re.compile(r"[a-zA-Z][a-zA-Z0-9_]{0,47}", re.ASCII)


class Clause(NamedTuple):
    label: str
    inputs: tuple[str, ...]
    output: str


class Task(NamedTuple):
    clauses: tuple[Clause, ...]
    goal: str

    def symbols(self):
        names = {self.goal}
        for c in self.clauses:
            names.update(c.inputs)
            names.add(c.output)
        return sorted(names)

    def fingerprint(self):
        lines = ["H1.2"]
        for c in self.clauses:
            lines.append(" ".join((c.label, *c.inputs, "->", c.output)))
        lines.append("? " + self.goal)
        return hashlib.sha256(("\n".join(lines) + "\n").encode("ascii")).hexdigest()


def read_utf8(path):
    target = Path(path)
    if target.is_symlink():
        raise ValueError("symlinks are not permitted")
    with target.open("rb") as stream:
        data = stream.read(LIMIT + 1)
    if len(data) > LIMIT:
        raise ValueError("file exceeds 64 KiB")
    return data.decode("utf-8")


def problem(text):
    """Parse once. Preserve rule order for binding and exporting the exact input."""
    if not isinstance(text, str):
        raise ValueError("expected problem source string")
    rows = []
    end = None
    ids = set()
    for no, line in enumerate(text.splitlines(), 1):
        t = line.partition("#")[0].split()
        if not t:
            continue
        if end is not None:
            raise ValueError("query must be last")
        match t:
            case ["query", g] if NAME.fullmatch(g):
                end = g
                continue
            case ["fact", tag, result]:
                conditions = []
            case ["infer", tag, *conditions, "->", result] if 1 <= len(conditions) <= 2:
                pass
            case _:
                raise ValueError(f"line {no}: invalid statement")
        if tag in ids or not all(map(NAME.fullmatch, [tag, result, *conditions])):
            raise ValueError(f"line {no}: duplicate label or bad identifier")
        ids.add(tag)
        rows.append(Clause(tag, tuple(conditions), result))
    if end is None or len(rows) > 128:
        raise ValueError("expected one query and at most 128 clauses")
    task = Task(tuple(rows), end)
    if len(task.symbols()) > 96:
        raise ValueError("too many atoms")
    return task


def decode(text):
    if not isinstance(text, str):
        raise ValueError("expected JSON string")

    def unique(pairs):
        fields = dict(pairs)
        if len(fields) != len(pairs):
            raise ValueError("repeated key")
        return fields

    def bad_number(_):
        raise ValueError("only bounded integer references allowed")

    # The deepest valid form is an object containing a list of step lists.
    depth = 0
    quoted = escaped = False
    for char in text:
        if quoted:
            if escaped:
                escaped = False
            elif char == chr(92):
                escaped = True
            elif char == '"':
                quoted = False
        elif char == '"':
            quoted = True
        elif char in "[{":
            depth += 1
            if depth > 3:
                raise ValueError("excessive nesting")
        elif char in "]}":
            depth -= 1
    try:
        return json.loads(
            text,
            object_pairs_hook=unique,
            parse_constant=bad_number,
            parse_float=bad_number,
            parse_int=lambda s: (
                int(s) if len(s) <= 3 and s.isdecimal() else bad_number(s)
            ),
        )
    except RecursionError as err:
        raise ValueError("too deeply nested") from err


def inspect(task, witness):
    """Check either explicit backward references or a characteristic set.
    The proof branch returns resolved clauses. The other returns a set of atoms.
    """
    if type(witness) is not dict or witness.get("h1") != task.fingerprint():
        raise ValueError("problem digest mismatch")
    if witness.keys() == {"h1", "true"}:
        chosen = witness["true"]
        if type(chosen) is not list or any(type(x) is not str for x in chosen):
            raise ValueError("expected a list of true atoms")
        yes = frozenset(chosen)
        if (
            len(yes) != len(chosen)
            or not yes.issubset(task.symbols())
            or task.goal in yes
        ):
            raise ValueError("invalid atom assignment")
        for clause in task.clauses:
            if yes.issuperset(clause.inputs) and clause.output not in yes:
                raise ValueError(f"unsatisfied clause {clause.label}")
        return yes
    if witness.keys() != {"h1", "derive"}:
        raise ValueError("expected exactly one certificate")
    steps = witness["derive"]
    if type(steps) is not list or not 1 <= len(steps) <= len(task.symbols()):
        raise ValueError("invalid proof length")
    table = {c.label: c for c in task.clauses}
    path, reach, heads = [], [], set()
    for n, item in enumerate(steps):
        if (
            type(item) is not list
            or not item
            or type(item[0]) is not str
            or item[0] not in table
        ):
            raise ValueError(f"bad step {n}")
        clause = table[item[0]]
        if clause.output in heads or len(item) != 1 + len(clause.inputs):
            raise ValueError(f"non-unique output or wrong arity at {n}")
        mask = 1 << n
        for idx, atom in zip(item[1:], clause.inputs):
            if type(idx) is not int or not 0 <= idx < n or path[idx].output != atom:
                raise ValueError(f"bad reference at {n}")
            mask |= reach[idx]
        heads.add(clause.output)
        path.append(clause)
        reach.append(mask)
    if path[-1].output != task.goal or reach[-1] != (1 << len(path)) - 1:
        raise ValueError("wrong conclusion or unused steps")
    return tuple(path)


def produce(task):
    """Single-justification textbook fixed point. Checking does not call this function."""
    chosen = {}
    for _ in range(len(task.symbols())):
        fresh = [
            c
            for c in task.clauses
            if c.output not in chosen and set(c.inputs) <= chosen.keys()
        ]
        if not fresh:
            break
        for c in fresh:
            chosen.setdefault(c.output, c)
    bundle = {"h1": task.fingerprint()}
    if task.goal not in chosen:
        bundle["true"] = sorted(chosen)
    else:
        positions = {}
        path = []

        def visit(s):
            if s not in positions:
                c = chosen[s]
                args = [visit(a) for a in c.inputs]
                positions[s] = len(path)
                path.append([c.label, *args])
            return positions[s]

        visit(task.goal)
        bundle["derive"] = path
    inspect(task, bundle)
    return bundle


def module(task, witness):
    """Encode the entire clause list as data for the proved Lean checker."""
    checked = inspect(task, witness)
    order = task.symbols()
    nums = {s: k for k, s in enumerate(order)}

    def encode(rows):
        return (
            "["
            + ",\n  ".join(
                "⟨"
                + str([nums[a] for a in c.inputs])
                + ", "
                + str(nums[c.output])
                + "⟩"
                for c in rows
            )
            + "]"
        )

    target = nums[task.goal]
    lines = [
        "import Horn",
        "open Horn",
        "namespace Replay",
        "set_option maxHeartbeats 2000000",
        "set_option maxRecDepth 4096",
        "-- H1.2 " + task.fingerprint(),
        "-- Atoms starting at 0: " + ", ".join(order),
        "def rules : List Rule := " + encode(task.clauses),
    ]
    if isinstance(checked, tuple):
        lines += [
            "def evidence : List Rule := " + encode(checked),
            f"theorem verdict : Entails rules {target} :=",
            "  proof_sound (steps := evidence) (by decide)",
        ]
    else:
        vals = sorted(nums[a] for a in checked)
        lines += [
            f"def assignment (a : Nat) : Bool := ({vals} : List Nat).contains a",
            f"theorem verdict : ¬ Entails rules {target} :=",
            "  counterexample_sound (v := assignment) (by decide)",
        ]
    return "\n".join([*lines, "#print axioms verdict", "end Replay", ""])


def verify_lean_source(task, witness, lean_source):
    """Verify that a Lean replay file matches the exact rule list and verdict for (task, witness)."""
    expected = module(task, witness)
    if lean_source != expected:
        raise ValueError("Lean replay module does not match problem and certificate")
    return expected


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    cmds = ap.add_subparsers(required=True, dest="operation")
    cmds.add_parser("solve").add_argument("task")
    reader = cmds.add_parser("check")
    reader.add_argument("task")
    reader.add_argument("json")
    reader.add_argument("--lean-out", metavar="NEW_FILE")
    args = ap.parse_args()
    try:
        task = problem(read_utf8(args.task))
        if args.operation == "solve":
            print(json.dumps(produce(task), separators=(",", ":")))
        else:
            witness = decode(read_utf8(args.json))
            evidence = inspect(task, witness)
            if args.lean_out:
                out_path = Path(args.lean_out)
                if out_path.is_symlink() or out_path.parent.is_symlink():
                    raise ValueError("symlinks are not permitted for --lean-out")
                source = module(task, witness)
                with open(out_path, "x", encoding="utf-8", newline="\n") as f:
                    f.write(source)
            print(
                "ENTAILS" if isinstance(evidence, tuple) else "DOES_NOT_ENTAIL",
                task.fingerprint(),
            )
        return 0
    except (ValueError, OSError) as err:
        print("REJECTED", err, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
