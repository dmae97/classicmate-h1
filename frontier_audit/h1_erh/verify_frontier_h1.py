"""Verify all 23 ERH blueprint and December 2026 12-conjecture ClassicMate H1 certificates.

Checks byte-for-byte parity between Python (h1.py) and Rust (h1-rs), expected ENTAILS /
DOES_NOT_ENTAIL verdicts, checked-in JSON/Lean artifacts, and optional Lean 4 Horn.lean replay.
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import h1
import verify_lean

H1_PY = ROOT / "h1.py"
H1_RS = ROOT / "rust" / "target" / "release" / "h1-rs"

EXPECTED_TOP_LEVEL = [
    ("01_erh_comparison_contradiction", "ENTAILS", 12),
    ("02_dedekind_to_rh_grh_erh", "ENTAILS", 25),
    ("03_full_openai_erh_pipeline", "ENTAILS", 37),
    ("04_necessity_drop_prime_target", "DOES_NOT_ENTAIL", 0),
    ("05_necessity_drop_digit_primes", "DOES_NOT_ENTAIL", 0),
    ("06_necessity_drop_arithmetic_bound", "DOES_NOT_ENTAIL", 0),
    ("07_necessity_drop_gain_lower_bound", "DOES_NOT_ENTAIL", 0),
    ("08_necessity_drop_functional_reflection", "DOES_NOT_ENTAIL", 0),
    ("09_necessity_drop_unique_ideal_norm_q", "DOES_NOT_ENTAIL", 0),
]

EXPECTED_DEEP_AND_CORPUS = [
    ("01_upper_activation_cap5", "ENTAILS", 15),
    ("02_lower_resonance_unbounded", "ENTAILS", 16),
    ("03_deep_erh_full_to_rh", "ENTAILS", 40),
    ("04_dec11_corpus_covered_chain", "ENTAILS", 9),
    ("05_drop_pressure_envelope", "DOES_NOT_ENTAIL", 0),
    ("06_drop_activation_transfer", "DOES_NOT_ENTAIL", 0),
    ("07_drop_high_bridge", "DOES_NOT_ENTAIL", 0),
    ("08_drop_global_product_formula", "DOES_NOT_ENTAIL", 0),
    ("09_drop_fan_splitting", "DOES_NOT_ENTAIL", 0),
    ("10_drop_pulse_saturation", "DOES_NOT_ENTAIL", 0),
    ("11_drop_clock_upgrade", "DOES_NOT_ENTAIL", 0),
    ("12_drop_digitsum_carry_ind", "DOES_NOT_ENTAIL", 0),
    ("13_drop_atg_corpus_root", "DOES_NOT_ENTAIL", 0),
    ("14_mumford_tate_spec_gap", "DOES_NOT_ENTAIL", 0),
]


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> str:
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise SystemExit(
            f"Command failed (exit {proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc.stdout + proc.stderr


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 Horn.lean replay.")
    parser.add_argument("--skip-rust", action="store_true", help="Skip Rust h1-rs parity checks.")
    args = parser.parse_args()

    use_rust = not args.skip_rust and H1_RS.is_file()
    if not args.skip_rust and not H1_RS.is_file():
        raise SystemExit(
            f"Missing compiled Rust checker at {H1_RS}; build via 'cd rust && cargo build --release' or pass --skip-rust"
        )

    suites = [
        (HERE / "top_level", EXPECTED_TOP_LEVEL),
        (HERE / "deep_and_corpus", EXPECTED_DEEP_AND_CORPUS),
    ]

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        clean_env = {
            k: v
            for k, v in os.environ.items()
            if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"}
        }
        clean_env["LEAN_PATH"] = str(work)

        if not args.skip_lean:
            run_cmd(
                ["lean", "-DwarningAsError=true", "-o", str(work / "Horn.olean"), "Horn.lean"],
                cwd=ROOT,
                env=clean_env,
            )

        checked = 0
        top_level_live: list[dict[str, object]] = []
        for suite_dir, cases in suites:
            for stem, expected_verdict, expected_steps in cases:
                h1_path = suite_dir / f"{stem}.h1"
                json_path = suite_dir / f"{stem}.json"
                lean_path = suite_dir / f"{stem}.lean"

                py_solve = run_cmd([sys.executable, "-B", str(H1_PY), "solve", str(h1_path)], ROOT).strip()
                saved_json = h1.read_utf8(json_path).strip()
                if py_solve != saved_json:
                    raise SystemExit(f"Checked-in JSON mismatch on {suite_dir.name}/{stem}")

                if use_rust:
                    rs_solve = run_cmd([str(H1_RS), "solve", str(h1_path)], ROOT).strip()
                    if rs_solve != py_solve:
                        raise SystemExit(f"Python vs Rust solve mismatch on {suite_dir.name}/{stem}")

                gen_lean = work / f"{suite_dir.name}_{stem}.lean"
                py_chk = run_cmd(
                    [
                        sys.executable,
                        "-B",
                        str(H1_PY),
                        "check",
                        str(h1_path),
                        str(json_path),
                        "--lean-out",
                        str(gen_lean),
                    ],
                    ROOT,
                ).strip()
                if use_rust:
                    gen_lean_rs = work / f"{suite_dir.name}_{stem}_rs.lean"
                    rs_chk = run_cmd(
                        [
                            str(H1_RS),
                            "check",
                            str(h1_path),
                            str(json_path),
                            "--lean-out",
                            str(gen_lean_rs),
                        ],
                        ROOT,
                    ).strip()
                    if rs_chk != py_chk:
                        raise SystemExit(f"Python vs Rust check mismatch on {suite_dir.name}/{stem}")
                    if gen_lean.read_bytes() != gen_lean_rs.read_bytes():
                        raise SystemExit(f"Python vs Rust Lean module mismatch on {suite_dir.name}/{stem}")

                verdict, digest = py_chk.split()
                if verdict != expected_verdict:
                    raise SystemExit(f"Verdict mismatch on {stem}: got {verdict}, expected {expected_verdict}")

                cert = h1.decode(py_solve)
                actual_steps = len(cert.get("derive", []))
                if actual_steps != expected_steps:
                    raise SystemExit(f"Step count mismatch on {stem}: got {actual_steps}, expected {expected_steps}")

                if gen_lean.read_text(encoding="utf-8") != h1.read_utf8(lean_path):
                    raise SystemExit(f"Checked-in Lean replay mismatch on {suite_dir.name}/{stem}")

                if suite_dir.name == "top_level":
                    top_level_live.append(
                        {
                            "name": stem,
                            "verdict": verdict,
                            "sha256": digest,
                            "steps": actual_steps,
                            "countermodel_true_atoms": cert.get("true", []),
                        }
                    )

                if not args.skip_lean:
                    log = run_cmd(["lean", "-DwarningAsError=true", str(gen_lean)], ROOT, env=clean_env)
                    if "sorryAx" in log or "warning:" in log:
                        raise SystemExit(f"Lean replay warning/sorry on {stem}:\n{log}")
                    try:
                        verify_lean.check_axiom_policy(["Replay.verdict"], log)
                    except ValueError as err:
                        raise SystemExit(f"Axiom policy failed on {stem}: {err}\n{log}") from err

                checked += 1

        summary_path = HERE / "top_level" / "summary.json"
        saved_summary = h1.decode(h1.read_utf8(summary_path))
        if not isinstance(saved_summary, list) or len(saved_summary) != len(top_level_live):
            raise SystemExit("Checked-in top_level/summary.json length mismatch")
        for saved_row, live_row in zip(saved_summary, top_level_live):
            for key in ("name", "verdict", "sha256", "steps", "countermodel_true_atoms"):
                if saved_row.get(key) != live_row[key]:
                    raise SystemExit(
                        f"Checked-in top_level/summary.json mismatch on {live_row['name']}.{key}"
                    )

    print(
        f"FRONTIER_H1_OK ({checked}/23 certificates verified; rust={use_rust}; "
        f"lean={not args.skip_lean})"
    )


if __name__ == "__main__":
    main()
