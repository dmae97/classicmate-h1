"""Compile both bare-prelude Lean 4.34.1 ERH core files and assert zero axioms on all 16 theorems."""

from __future__ import annotations

import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent

SUITES = [
    (
        "RiemannComparisonCore",
        [
            "RiemannHumanProof.filter_eventually_frequently_absurd",
            "RiemannHumanProof.finite_comparison_no_off_critical_zero",
            "RiemannHumanProof.finite_comparison_critical_line",
            "RiemannHumanProof.strip_reflection_pinch",
            "RiemannHumanProof.nontrivial_zero_in_strip_reduction",
            "RiemannHumanProof.critical_line_implies_riemann_hypothesis",
            "RiemannHumanProof.erh_implies_grh_and_rh",
            "RiemannHumanProof.stepanov_product_formula_bound",
            "RiemannHumanProof.digit_split_rank_preservation",
            "RiemannHumanProof.concrete_five_vs_unbounded_gain_contradiction",
        ],
    ),
    (
        "DeepERHBlueprint",
        [
            "DeepERHBlueprint.bose_halfline_fee_damping_bound",
            "DeepERHBlueprint.activation_three_part_cap_five",
            "DeepERHBlueprint.galois_conjugation_view_invariance",
            "DeepERHBlueprint.fan_splitting_threshold_compose",
            "DeepERHBlueprint.digitsum_precision_telescoping_induction",
            "DeepERHBlueprint.deep_upper_five_vs_telescoping_gain_contradiction",
        ],
    ),
]

AXIOM_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")
AXIOM_DECL_RE = re.compile(r"^\s*(?:private\s+)?axiom\b", re.M)


def run_lean(args: list[str], env: dict[str, str], cwd: Path = HERE) -> str:
    proc = subprocess.run(
        ["lean", *args],
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        check=False,
        timeout=120,
    )
    out = proc.stdout + proc.stderr
    if proc.returncode != 0:
        raise SystemExit(f"Lean failed (exit {proc.returncode}): lean {' '.join(args)}\n{out}")
    return out


def main() -> None:
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        clean_env = {
            k: v
            for k, v in os.environ.items()
            if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"}
        }
        clean_env["LEAN_PATH"] = str(work)

        version = run_lean(["--version"], clean_env).strip()
        print(version)

        verified = 0
        for mod, theorems in SUITES:
            src_path = HERE / f"{mod}.lean"
            src_text = src_path.read_text(encoding="utf-8")
            if AXIOM_DECL_RE.search(src_text):
                raise SystemExit(f"Source file {mod}.lean contains an axiom declaration")

            log = run_lean(["-DwarningAsError=true", "-o", str(work / f"{mod}.olean"), f"{mod}.lean"], clean_env)
            if "warning:" in log or "sorryAx" in log:
                raise SystemExit(f"Unexpected warning/sorry in {mod}.lean:\n{log}")

            check_file = work / f"Check_{mod}.lean"
            check_lines = ["prelude", f"import {mod}", *[f"#print axioms {thm}" for thm in theorems], ""]
            check_file.write_text("\n".join(check_lines), encoding="utf-8")
            axiom_log = run_lean(["-DwarningAsError=true", str(check_file)], clean_env)

            zero_set: set[str] = set()
            for raw in axiom_log.splitlines():
                m = AXIOM_NONE_RE.match(raw.strip())
                if m:
                    zero_set.add(m.group(1))

            missing = [t for t in theorems if t not in zero_set]
            if missing:
                raise SystemExit(f"{mod}: theorems did not report zero axioms: {missing}\nFull log:\n{axiom_log}")
            verified += len(theorems)

    print(f"ZERO_AXIOM_LEAN_OK ({verified}/16 theorems verified with 0 axioms)")


if __name__ == "__main__":
    main()
