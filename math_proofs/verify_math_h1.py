from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "math_proofs"
H1_PY = ROOT / "h1.py"
H1_RS = ROOT / "rust/target/release/h1-rs"


def build_schur_rules(max_n: int) -> str:
    lines = [
        f"# Schur's Ramsey Sum Theorem on {{1..{max_n}}}: x + y = z forbids monochromatic {{x, y, z}}.",
        "fact sym_r1 R1",
    ]
    rid = 0
    triples = [(x, y, x + y) for x in range(1, max_n + 1) for y in range(x, max_n + 1) if x + y <= max_n]
    for x, y, z in triples:
        rid += 1
        if x == y:
            lines.append(f"infer r_self_{x}_{z}_{rid} R{x} -> B{z}")
            rid += 1
            lines.append(f"infer b_self_{x}_{z}_{rid} B{x} -> R{z}")
            rid += 1
            lines.append(f"infer r_clash_{x}_{z}_{rid} R{x} R{z} -> SchurContradiction")
            rid += 1
            lines.append(f"infer b_clash_{x}_{z}_{rid} B{x} B{z} -> SchurContradiction")
        else:
            lines.append(f"infer r_fwd_{x}_{y}_{z}_{rid} R{x} R{y} -> B{z}")
            rid += 1
            lines.append(f"infer r_bwd1_{x}_{y}_{z}_{rid} R{x} R{z} -> B{y}")
            rid += 1
            lines.append(f"infer r_bwd2_{x}_{y}_{z}_{rid} R{y} R{z} -> B{x}")
            rid += 1
            lines.append(f"infer b_fwd_{x}_{y}_{z}_{rid} B{x} B{y} -> R{z}")
            rid += 1
            lines.append(f"infer b_bwd1_{x}_{y}_{z}_{rid} B{x} B{z} -> R{y}")
            rid += 1
            lines.append(f"infer b_bwd2_{x}_{y}_{z}_{rid} B{y} B{z} -> R{x}")
    for k in range(1, max_n + 1):
        rid += 1
        lines.append(f"infer color_clash_{k}_{rid} R{k} B{k} -> SchurContradiction")
    lines.append("query SchurContradiction")
    return "\n".join(lines) + "\n"


def build_bezout_z12(goal: str) -> str:
    lines = [
        "# Ideal (4) + (6) in Z/12Z: generators 0, 4, 6 and closure under +4 mod 12 and +6 mod 12.",
        "fact gen0 I0",
        "fact gen4 I4",
        "fact gen6 I6",
    ]
    for a in range(12):
        lines.append(f"infer add4_{a} I{a} -> I{(a + 4) % 12}")
        lines.append(f"infer add6_{a} I{a} -> I{(a + 6) % 12}")
    lines += [
        "infer ev02 I0 I2 -> Ev02",
        "infer ev024 Ev02 I4 -> Ev024",
        "infer ev0246 Ev024 I6 -> Ev0246",
        "infer ev02468 Ev0246 I8 -> Ev02468",
        "infer ev_all Ev02468 I10 -> EvenIdeal2",
        f"query {goal}",
    ]
    return "\n".join(lines) + "\n"


def build_lattice_d36() -> str:
    divs = [1, 2, 3, 4, 6, 9, 12, 18, 36]
    covers = [(1, 2), (1, 3), (2, 4), (2, 6), (3, 6), (3, 9), (4, 12), (6, 12), (6, 18), (9, 18), (12, 36), (18, 36)]
    lines = ["# Divisibility lattice D_36: Hasse covers, reflexivity, transitivity, gcd(12,18)=6, lcm(12,18)=36."]
    for d in divs:
        lines.append(f"fact refl_{d} D_{d}_{d}")
    for a, b in covers:
        lines.append(f"fact cov_{a}_{b} D_{a}_{b}")
    for a in divs:
        for b in divs:
            for c in divs:
                if a < b < c and (b % a == 0) and (c % b == 0):
                    lines.append(f"infer tr_{a}_{b}_{c} D_{a}_{b} D_{b}_{c} -> D_{a}_{c}")
    lines += [
        "infer cd6 D_6_12 D_6_18 -> CommonDiv6",
        "infer max_cd12 D_1_6 D_2_6 -> MaxCD12",
        "infer max_cd123 MaxCD12 D_3_6 -> MaxCD123",
        "infer gcd_ok CommonDiv6 MaxCD123 -> Gcd12_18_Eq_6",
        "infer cm36 D_12_36 D_18_36 -> CommonMul36",
        "infer lcm_ok CommonMul36 D_36_36 -> Lcm12_18_Eq_36",
        "infer lattice_thm Gcd12_18_Eq_6 Lcm12_18_Eq_36 -> LatticeD36GcdLcmTheorem",
        "query LatticeD36GcdLcmTheorem",
    ]
    return "\n".join(lines) + "\n"


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    specs = [
        ("schur_s2_5_unsat", build_schur_rules(5), "ENTAILS"),
        ("schur_s2_4_witness", build_schur_rules(4), "DOES_NOT_ENTAIL"),
        ("bezout_z12_ideal", build_bezout_z12("EvenIdeal2"), "ENTAILS"),
        ("bezout_z12_proper", build_bezout_z12("I1"), "DOES_NOT_ENTAIL"),
        ("lattice_d36_gcd_lcm", build_lattice_d36(), "ENTAILS"),
    ]

    with tempfile.TemporaryDirectory() as tmp:
        olean_dir = Path(tmp)
        clean_env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
        clean_env["LEAN_PATH"] = str(olean_dir)
        subprocess.run(
            ["elan", "run", "leanprover/lean4:v4.36.0", "lean", "-DwarningAsError=true", "-o", str(olean_dir / "Horn.olean"), str(ROOT / "Horn.lean")],
            check=True,
            cwd=ROOT,
            env=clean_env,
        )

        results = []
        for name, text, expected_verdict in specs:
            h1_path = OUT / f"{name}.h1"
            json_path = OUT / f"{name}.json"
            lean_path = OUT / f"{name}.lean"
            lean_path.unlink(missing_ok=True)
            h1_path.write_text(text, encoding="utf-8")

            py_solve = subprocess.check_output([sys.executable, "-B", str(H1_PY), "solve", str(h1_path)], text=True).strip()
            rs_solve = subprocess.check_output([str(H1_RS), "solve", str(h1_path)], text=True).strip()
            assert py_solve == rs_solve, f"Python vs Rust certificate mismatch on {name}"
            json_path.write_text(py_solve + "\n", encoding="utf-8")

            py_chk = subprocess.check_output([sys.executable, "-B", str(H1_PY), "check", str(h1_path), str(json_path), "--lean-out", str(lean_path)], text=True).strip()
            rs_chk = subprocess.check_output([str(H1_RS), "check", str(h1_path), str(json_path)], text=True).strip()
            assert py_chk == rs_chk, f"Check mismatch on {name}: {py_chk} vs {rs_chk}"
            verdict, digest = py_chk.split()
            assert verdict == expected_verdict, f"Unexpected verdict on {name}: {verdict} != {expected_verdict}"

            lean_out = subprocess.check_output(
                ["elan", "run", "leanprover/lean4:v4.36.0", "lean", "-DwarningAsError=true", str(lean_path)],
                text=True,
                stderr=subprocess.STDOUT,
                cwd=ROOT,
                env=clean_env,
            ).strip()
            assert "sorryAx" not in lean_out and "warning:" not in lean_out, lean_out

            cert = json.loads(py_solve)
            detail = f"{len(cert['derive'])} proof steps" if "derive" in cert else f"{len(cert['true'])} true atoms: {cert['true']}"
            results.append({
                "name": name,
                "verdict": verdict,
                "sha256": digest,
                "detail": detail,
                "lean_axioms": lean_out,
            })
            print(f"[H1_MATH_OK] {name}: {verdict} ({detail}) | Lean: {lean_out}")

    (OUT / "summary.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("ALL_5_H1_MATHEMATICAL_THEOREMS_VERIFIED")


if __name__ == "__main__":
    main()
