"""Replay every example in an isolated directory, audit axioms, and require four adversarial rejections."""

from __future__ import annotations

import argparse
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import h1

ROOT = Path(__file__).resolve().parent
PERMITTED_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
AXIOM_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")
AXIOM_LIST_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")


def parse_axioms(log: str) -> dict[str, set[str]]:
    if not isinstance(log, str):
        raise ValueError("Expected Lean axiom output log to be a string")
    found: dict[str, set[str]] = {}
    for raw in log.splitlines():
        line = raw.strip()
        m_none = AXIOM_NONE_RE.match(line)
        if m_none:
            name = m_none.group(1)
            if name in found:
                raise ValueError(f"Duplicate #print axioms report for {name}")
            found[name] = set()
            continue
        m_list = AXIOM_LIST_RE.match(line)
        if m_list:
            name = m_list.group(1)
            if name in found:
                raise ValueError(f"Duplicate #print axioms report for {name}")
            items = [item.strip() for item in m_list.group(2).split(",") if item.strip()]
            found[name] = set(items)
    return found


def check_axiom_policy(names: list[str], log: str) -> dict[str, set[str]]:
    if not names or any(not isinstance(n, str) or not n.strip() for n in names):
        raise ValueError("Expected non-empty axiom target list of declaration names")
    if len(set(names)) != len(names):
        raise ValueError("Duplicate declaration names in axiom target list")
    reported = parse_axioms(log)
    expected = set(names)
    extra = sorted(set(reported) - expected)
    if extra:
        raise ValueError(f"Unexpected #print axioms output for: {extra}")
    for name in names:
        if name not in reported:
            raise ValueError(f"Missing #print axioms output for {name}")
        disallowed = reported[name] - PERMITTED_AXIOMS
        if disallowed:
            raise ValueError(f"Disallowed axioms for {name}: {sorted(disallowed)}")
    return reported


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--allow-any-lean4",
        action="store_true",
        help="Accept any Lean 4 release instead of requiring the exact lean-toolchain version.",
    )
    args = parser.parse_args()


    with TemporaryDirectory() as folder:
        work = Path(folder)
        clean_env = {
            k: v
            for k, v in os.environ.items()
            if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"}
        }
        clean_env["LEAN_PATH"] = str(work)

        def run(*lean_args):
            proc = subprocess.run(
                ["lean", *lean_args],
                cwd=ROOT,
                env=clean_env,
                capture_output=True,
                text=True,
                check=False,
                timeout=90,
            )
            return proc.returncode, proc.stdout + proc.stderr

        code, version = run("--version")
        release = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
        if code:
            raise SystemExit("Failed to invoke Lean\n" + version)
        if not args.allow_any_lean4 and ("version " + release + ",") not in version:
            raise SystemExit("Expected Lean " + release + "\n" + version)
        print(version.strip())

        def accept(names: list[str], *lean_args):
            code, log = run("-DwarningAsError=true", *lean_args)
            if code or "sorryAx" in log or "warning:" in log:
                raise SystemExit("Lean replay failed\n" + log)
            try:
                check_axiom_policy(names, log)
            except ValueError as err:
                raise SystemExit(f"{err}\n{log}") from err
            print(log.strip())

        accept(
            [
                "Horn." + s
                for s in (
                    "walk_sound",
                    "proof_sound",
                    "counterexample_sound",
                    "exclusive",
                    "walk_monotonic_seen",
                )
            ],
            "-o",
            work / "Horn.olean",
            "Horn.lean",
        )

        for stem in ("permit", "missing", "join", "loop"):
            path = ROOT / "examples" / stem
            task = h1.problem(h1.read_utf8(path.with_suffix(".h1")))
            cert = h1.decode(h1.read_utf8(path.with_suffix(".json")))
            src = h1.verify_lean_source(task, cert, h1.read_utf8(path.with_suffix(".lean")))
            generated = work / (stem + ".lean")
            generated.write_text(src, encoding="utf-8")
            print(stem)
            accept(["Replay.verdict"], generated)


            if stem in ("permit", "missing"):
                bad = src.replace("steps := evidence", "steps := []").replace(
                    "v := assignment", "v := fun _ => true"
                )
                broken = work / f"Invalid_{stem}.lean"
                broken.write_text(bad, encoding="utf-8")
                code, log = run(broken)
                if (
                    not code
                    or "Tactic `decide` proved that the proposition" not in log
                    or "is false" not in log
                ):
                    raise SystemExit("Expected a false proposition\n" + log)
                print(f"Rejected invalid {stem} witness")

        # Adversarial rejection 3: indirect custom axiom backdoor caught by #print axioms policy.
        backdoor = work / "Backdoor.lean"
        backdoor.write_text(
            "\n".join(
                [
                    "import Horn",
                    "open Horn",
                    "namespace Replay",
                    "axiom hidden_backdoor : False",
                    "private theorem helper (P : Prop) : P := False.elim hidden_backdoor",
                    "def rules : List Rule := []",
                    "theorem verdict : Entails rules 0 := helper _",
                    "#print axioms verdict",
                    "end Replay",
                    "",
                ]
            ),
            encoding="utf-8",
        )
        code, log = run(backdoor)
        if code != 0:
            raise SystemExit("Expected Backdoor.lean to elaborate so axiom policy catches it\n" + log)
        try:
            check_axiom_policy(["Replay.verdict"], log)
        except ValueError as err:
            if "hidden_backdoor" not in str(err):
                raise SystemExit(f"Unexpected backdoor error: {err}") from err
            print("Rejected indirect custom axiom (hidden_backdoor)")
        else:
            raise SystemExit("Axiom policy failed to reject hidden_backdoor")

        # Adversarial rejection 4: sorryAx caught by warning and axiom policy.
        sorry_file = work / "SorryProof.lean"
        sorry_file.write_text(
            "\n".join(
                [
                    "import Horn",
                    "open Horn",
                    "namespace Replay",
                    "def rules : List Rule := []",
                    "theorem verdict : Entails rules 0 := sorry",
                    "#print axioms verdict",
                    "end Replay",
                    "",
                ]
            ),
            encoding="utf-8",
        )
        code, log = run(sorry_file)
        try:
            check_axiom_policy(["Replay.verdict"], log)
        except ValueError as err:
            if "sorryAx" not in str(err):
                raise SystemExit(f"Unexpected sorry error: {err}") from err
            print("Rejected sorryAx witness")
        else:
            raise SystemExit("Axiom policy failed to reject sorryAx")

        print("PASS — four examples verified and four adversarial corruptions rejected")


if __name__ == "__main__":
    main()
