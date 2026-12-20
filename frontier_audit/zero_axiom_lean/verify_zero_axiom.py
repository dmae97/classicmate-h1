"""Compile all three bare-prelude zero-Mathlib Lean 4.34.1 files and assert zero axioms on all 24 theorems."""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import h1  # noqa: E402  (repo-root module, path set just above)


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
    (
        "Dec11ConjecturesCore",
        [
            "Dec11ConjecturesCore.abc_uniform_bound_implies_finite_box",
            "Dec11ConjecturesCore.abc_quality_exceeds_implies_radical_exceeds",
            "Dec11ConjecturesCore.schanuel_transcendence_rank_lower_bound",
            "Dec11ConjecturesCore.schanuel_e_pi_algebraic_independence_reduction",
            "Dec11ConjecturesCore.vojta_truncated_height_to_northcott_bound",
            "Dec11ConjecturesCore.zilber_pink_optimal_degree_sum_bound",
            "Dec11ConjecturesCore.leopoldt_gross_kuzmin_rank_conservation",
            "Dec11ConjecturesCore.atg_root_withdrawal_taints_corpus_chain",
        ],
    ),
]

AXIOM_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")
AXIOM_LIST_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
AXIOM_DECL_RE = re.compile(
    r"(?:^\s*(?:(?:private|protected|local|noncomputable)\s+)*(?:axiom|opaque|unsafe)\b|"
    r"@\[[^\]]*\b(?:extern|implemented_by)\b|"
    r"\b(?:native_decide|Lean\.ofReduceBool|Lean\.trustCompiler|sorry|admit)\b)",
    re.M,
)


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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--allow-any-lean4",
        action="store_true",
        help="Accept any Lean 4 release instead of requiring the pinned lean-toolchain version.",
    )
    args = parser.parse_args()


    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        clean_env = {
            k: v
            for k, v in os.environ.items()
            if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"}
        }
        clean_env["LEAN_PATH"] = str(work)

        version = run_lean(["--version"], clean_env).strip()
        pinned_tc = h1.reject_symlink_ancestors(HERE / "lean-toolchain", "lean-toolchain")
        release = pinned_tc.read_text(encoding="utf-8").strip().split(":v")[-1]
        if not args.allow_any_lean4 and f"version {release}," not in version:
            raise SystemExit(f"Expected Lean {release} per lean-toolchain, got:\n{version}")
        print(version)

        verified = 0
        for mod, theorems in SUITES:
            src_path = h1.reject_symlink_ancestors(HERE / f"{mod}.lean", f"{mod}.lean")
            if not src_path.is_file():
                raise SystemExit(f"Source file {mod}.lean is not a regular file")
            src_text = src_path.read_text(encoding="utf-8")
            if AXIOM_DECL_RE.search(src_text):
                raise SystemExit(f"Source file {mod}.lean contains a forbidden axiom/extern/unsafe declaration")
            if "Mathlib" in src_text or re.search(r"^\s*import\s+", src_text, re.M):
                raise SystemExit(f"Source file {mod}.lean must have zero imports and zero Mathlib")

            log = run_lean(["-DwarningAsError=true", "-o", str(work / f"{mod}.olean"), f"{mod}.lean"], clean_env)
            if "warning:" in log or "sorryAx" in log:
                raise SystemExit(f"Unexpected warning/sorry in {mod}.lean:\n{log}")

            check_file = work / f"Check_{mod}.lean"
            check_lines = ["prelude", f"import {mod}", *[f"#print axioms {thm}" for thm in theorems], ""]
            check_file.write_text("\n".join(check_lines), encoding="utf-8")
            axiom_log = run_lean(["-DwarningAsError=true", str(check_file)], clean_env)

            zero_set: set[str] = set()
            for raw in axiom_log.splitlines():
                line = raw.strip()
                if not line:
                    continue
                if AXIOM_LIST_RE.match(line):
                    raise SystemExit(f"{mod}: non-zero axiom report detected: {line}")
                m = AXIOM_NONE_RE.match(line)
                if m:
                    name = m.group(1)
                    if name in zero_set:
                        raise SystemExit(f"{mod}: duplicate #print axioms report for {name}")
                    zero_set.add(name)

            expected = set(theorems)
            if zero_set != expected:
                missing = [t for t in theorems if t not in zero_set]
                extra = sorted(zero_set - expected)
                raise SystemExit(
                    f"{mod}: axiom report mismatch (missing={missing}, extra={extra})\nFull log:\n{axiom_log}"
                )
            verified += len(theorems)


    print(f"ZERO_AXIOM_LEAN_OK ({verified}/24 bare-prelude zero-Mathlib theorems verified with 0 axioms)")


if __name__ == "__main__":
    main()
