"""H1 v2: inspect a definite Horn certificate or generate a baseline witness."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import stat
import sys
from pathlib import Path
from typing import NamedTuple

LIMIT = 65536
MAX_CLAUSES = 128
MAX_ATOMS = 96
NAME = re.compile(r"[a-zA-Z][a-zA-Z0-9_]{0,47}", re.ASCII)
ASCII_WS = re.compile(r"[ \t\r\n\f]+")
ASCII_LINEBREAK = re.compile(r"\r\n|[\n\r\f\v]")


def _ascii_splitlines(text):
    lines = ASCII_LINEBREAK.split(text)
    if lines and lines[-1] == "":
        lines.pop()
    return lines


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


def reject_symlink_ancestors(path, label="path"):
    """Return the lexically absolute path, or raise ValueError if it or any ancestor is a symlink."""
    raw_str = os.fspath(path)
    if isinstance(raw_str, bytes) or "\x00" in raw_str or not raw_str.strip():
        raise ValueError(f"invalid {label}")
    target = Path(raw_str)
    if target.is_symlink():
        raise ValueError("symlinks are not permitted")
    abs_raw = target if target.is_absolute() else (Path.cwd() / target)
    cur = Path(abs_raw.anchor) if abs_raw.anchor else Path("/")
    parts = abs_raw.parts[1:] if abs_raw.anchor else abs_raw.parts
    for part in parts:
        if part in ("", "."):
            continue
        if part == "..":
            cur = cur.parent
        else:
            cur = cur / part
        if cur.is_symlink():
            raise ValueError("symlinks are not permitted")
    return cur


def _write_new_utf8(path, content, label="--lean-out"):
    """Create a brand-new UTF-8 file; every rejection names the file (Rust parity)."""
    try:
        _write_new_utf8_unchecked(path, content, label)
    except UnicodeError:
        raise
    except ValueError as err:
        raise ValueError(f"{os.fspath(path)}: {err}") from None


def _write_new_utf8_unchecked(path, content, label):
    """Never follow symlinks, never overwrite, never leave a partial file."""
    target = reject_symlink_ancestors(path, label)
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(str(target), flags, 0o644)
    except FileExistsError:
        raise ValueError("refusing to overwrite existing path or symlink") from None
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as stream:
            fd = -1
            stream.write(content)
    except BaseException:
        if fd >= 0:
            os.close(fd)
        # O_EXCL guarantees this process created the file, so removing it is safe.
        target.unlink(missing_ok=True)
        raise


def read_utf8(path):
    """Read a regular UTF-8 file of at most 64 KiB; every rejection names the file."""
    try:
        return _read_utf8_unchecked(path)
    except UnicodeDecodeError as err:
        raise ValueError(f"{path}: invalid UTF-8 at byte {err.start}") from None
    except ValueError as err:
        raise ValueError(f"{path}: {err}") from None


def _read_utf8_unchecked(path):
    target = reject_symlink_ancestors(path, "input file")
    flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
    )
    fd = os.open(str(target), flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError("expected a regular file")
        with os.fdopen(fd, "rb") as stream:
            fd = -1
            data = stream.read(LIMIT + 1)
    finally:
        if fd >= 0:
            os.close(fd)
    if len(data) > LIMIT:
        raise ValueError("file exceeds 64 KiB")
    return data.decode("utf-8")


def _check_utf8_size(text, label):
    if len(text) > LIMIT:
        raise ValueError("file exceeds 64 KiB")
    try:
        size = len(text.encode("utf-8"))
    except UnicodeEncodeError as exc:
        raise ValueError(f"invalid UTF-8 {label} string") from exc
    if size > LIMIT:
        raise ValueError("file exceeds 64 KiB")


def problem(text):
    """Parse once. Preserve rule order for binding and exporting the exact input."""
    if not isinstance(text, str):
        raise ValueError("expected problem source string")
    _check_utf8_size(text, "problem")
    rows = []
    end = None
    ids = set()
    for no, line in enumerate(_ascii_splitlines(text), 1):
        body = line.partition("#")[0].strip(" \t\r\n\f")
        t = ASCII_WS.split(body) if body else []
        if not t:
            continue
        if end is not None:
            raise ValueError("query must be last")
        match t:
            case ["query", g] if NAME.fullmatch(g):
                end = g
                continue
            case ["fact", tag, result]:
                conditions: list[str] = []
            case ["infer", tag, *conditions, "->", result] if 1 <= len(conditions) <= 2:
                pass
            case _:
                raise ValueError(f"line {no}: invalid statement")
        if tag in ids or not all(map(NAME.fullmatch, [tag, result, *conditions])):
            raise ValueError(f"line {no}: duplicate label or bad identifier")
        ids.add(tag)
        rows.append(Clause(tag, tuple(conditions), result))
    if end is None or len(rows) > MAX_CLAUSES:
        raise ValueError("expected one query and at most 128 clauses")
    task = Task(tuple(rows), end)
    if len(task.symbols()) > MAX_ATOMS:
        raise ValueError("too many atoms")
    return task


def _reject_lone_surrogates(value):
    if isinstance(value, str):
        for ch in value:
            code = ord(ch)
            if 0xD800 <= code <= 0xDFFF:
                raise ValueError("unpaired surrogate in JSON string")
    elif isinstance(value, list):
        for item in value:
            _reject_lone_surrogates(item)
    elif isinstance(value, dict):
        for k, v in value.items():
            _reject_lone_surrogates(k)
            _reject_lone_surrogates(v)


def decode(text):
    if not isinstance(text, str):
        raise ValueError("expected JSON string")
    _check_utf8_size(text, "certificate")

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
            if depth < 0:
                raise ValueError("unbalanced JSON brackets")
    try:
        parsed = json.loads(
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
    _reject_lone_surrogates(parsed)
    return parsed


def _validate_task(task):
    if not isinstance(task, Task):
        raise ValueError("expected a Task instance")
    if not isinstance(task.clauses, tuple) or len(task.clauses) > MAX_CLAUSES:
        raise ValueError("expected at most 128 clauses")
    if not isinstance(task.goal, str) or not NAME.fullmatch(task.goal):
        raise ValueError("invalid query atom")
    seen_labels = set()
    for c in task.clauses:
        if not isinstance(c, Clause):
            raise ValueError("expected Clause entries")
        if (
            not isinstance(c.label, str)
            or not NAME.fullmatch(c.label)
            or c.label in seen_labels
        ):
            raise ValueError("duplicate label or bad identifier")
        if not isinstance(c.inputs, tuple) or len(c.inputs) > 2:
            raise ValueError("clause must have at most 2 premises")
        if not isinstance(c.output, str) or not NAME.fullmatch(c.output):
            raise ValueError("bad clause conclusion identifier")
        for atom in c.inputs:
            if not isinstance(atom, str) or not NAME.fullmatch(atom):
                raise ValueError("bad clause premise identifier")
        seen_labels.add(c.label)
    symbols = task.symbols()
    if len(symbols) > MAX_ATOMS:
        raise ValueError("too many atoms")
    return symbols


def inspect(task, witness):
    """Check either explicit backward references or a characteristic set.
    The proof branch returns resolved clauses. The other returns a set of atoms.
    """
    symbols = _validate_task(task)
    if type(witness) is not dict or witness.get("h1") != task.fingerprint():
        raise ValueError("problem digest mismatch")
    if witness.keys() == {"h1", "true"}:
        chosen = witness["true"]
        if type(chosen) is not list or any(type(x) is not str for x in chosen):
            raise ValueError("expected a list of true atoms")
        yes = frozenset(chosen)
        if (
            len(yes) != len(chosen)
            or not yes.issubset(symbols)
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
    if type(steps) is not list or not 1 <= len(steps) <= len(symbols):
        raise ValueError("invalid proof length")
    table = {c.label: c for c in task.clauses}
    path: list[Clause] = []
    reach: list[int] = []
    heads: set[str] = set()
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
        for idx, atom in zip(item[1:], clause.inputs, strict=True):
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
    _validate_task(task)
    chosen: dict[str, Clause] = {}
    for clause in task.clauses:
        if not clause.inputs:
            chosen.setdefault(clause.output, clause)

    needs_index = False
    if chosen and task.goal not in chosen:
        facts = frozenset(chosen)
        for clause in task.clauses:
            args = clause.inputs
            if not args or clause.output in chosen:
                continue
            if args[0] not in facts or (len(args) == 2 and args[1] not in facts):
                needs_index = True
                break
            chosen[clause.output] = clause
            if clause.output == task.goal:
                break

    if needs_index:
        chosen = {}
        dependents: dict[str, list[int]] = {}
        pending = []
        ready = []
        for index, clause in enumerate(task.clauses):
            premises = dict.fromkeys(clause.inputs)
            pending.append(len(premises))
            if not premises:
                ready.append(index)
            for premise in premises:
                dependents.setdefault(premise, []).append(index)
        while ready:
            following = []
            # Preserve the first clause in source order on the earliest ready wave.
            for index in sorted(ready):
                clause = task.clauses[index]
                if clause.output in chosen:
                    continue
                chosen[clause.output] = clause
                for dependent in dependents.get(clause.output, ()):
                    pending[dependent] -= 1
                    if pending[dependent] == 0:
                        following.append(dependent)
            ready = following
    bundle = {"h1": task.fingerprint()}
    if task.goal not in chosen:
        bundle["true"] = sorted(chosen)
    else:
        positions: dict[str, int] = {}
        path: list[list[str | int]] = []

        def visit(s: str) -> int:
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
    if not isinstance(lean_source, str):
        raise ValueError("Lean replay source must be a string")
    expected = module(task, witness)
    if lean_source != expected:
        raise ValueError("Lean replay module does not match problem and certificate")
    return expected


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    cmds = ap.add_subparsers(required=True, dest="operation")
    cmds.add_parser("solve").add_argument("task")
    reader = cmds.add_parser("check", allow_abbrev=False)
    reader.add_argument("task")
    reader.add_argument("json")
    reader.add_argument("--lean-out", metavar="NEW_FILE", action="append", default=[])
    args = ap.parse_args()
    if args.operation == "check" and len(args.lean_out) > 1:
        reader.error("--lean-out may only be specified once")
    try:
        task = problem(read_utf8(args.task))
        if args.operation == "solve":
            print(json.dumps(produce(task), separators=(",", ":")))
        else:
            witness = decode(read_utf8(args.json))
            evidence = inspect(task, witness)
            if args.lean_out:
                _write_new_utf8(args.lean_out[0], module(task, witness))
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
