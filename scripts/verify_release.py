"""Public release verifier for ClassicMate H1 (classicmate-h1).

Checks SHA256SUMS integrity, Python unit tests, independent Rust checker tests
and Python-vs-Rust byte parity, plus optional Lean 4 formal replay verification.
"""

from __future__ import annotations

import argparse
import hashlib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_sha256sums() -> int:
    sums_path = ROOT / "SHA256SUMS"
    if not sums_path.is_file():
        raise SystemExit("Missing SHA256SUMS")
    checked = 0
    for lineno, raw in enumerate(sums_path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            raise SystemExit(f"SHA256SUMS line {lineno}: malformed entry")
        expected, rel = parts
        target = ROOT / rel
        if target.is_symlink() or not target.is_file():
            raise SystemExit(f"SHA256SUMS line {lineno}: missing regular file {rel}")
        actual = sha256_file(target)
        if actual != expected:
            raise SystemExit(f"SHA256SUMS mismatch for {rel}: expected {expected}, got {actual}")
        checked += 1
    if checked == 0:
        raise SystemExit("SHA256SUMS is empty")
    return checked


def run_step(label: str, cmd: list[str], cwd: Path) -> str:
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise SystemExit(
            f"[{label}] failed (exit {proc.returncode})\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc.stdout


def verify_python_rust_parity(rust_bin: Path) -> None:
    examples = ROOT / "examples"
    for stem in ("permit", "missing", "join", "loop"):
        h1_file = examples / f"{stem}.h1"
        json_file = examples / f"{stem}.json"
        py_solve = run_step(
            f"py-solve-{stem}", [sys.executable, "-B", str(ROOT / "h1.py"), "solve", str(h1_file)], ROOT
        )
        rs_solve = run_step(f"rs-solve-{stem}", [str(rust_bin), "solve", str(h1_file)], ROOT)
        if py_solve != rs_solve:
            raise SystemExit(f"Python vs Rust solve output mismatch on {stem}")

        py_check = run_step(
            f"py-check-{stem}",
            [sys.executable, "-B", str(ROOT / "h1.py"), "check", str(h1_file), str(json_file)],
            ROOT,
        )
        rs_check = run_step(
            f"rs-check-{stem}",
            [str(rust_bin), "check", str(h1_file), str(json_file)],
            ROOT,
        )
        if py_check != rs_check:
            raise SystemExit(f"Python vs Rust check output mismatch on {stem}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 replay step.")
    parser.add_argument("--skip-sums", action="store_true", help="Skip SHA256SUMS check.")
    args = parser.parse_args()

    if not args.skip_sums:
        count = verify_sha256sums()
        print(f"SHA256SUMS OK ({count} files)")

    run_step("python-unittest", [sys.executable, "-B", "-m", "unittest", "-v"], ROOT)
    print("PYTHON UNITTEST OK")

    rust_dir = ROOT / "rust"
    run_step("rust-test", ["cargo", "test"], rust_dir)
    run_step("rust-build", ["cargo", "build", "--release"], rust_dir)
    rust_bin = rust_dir / "target" / "release" / "h1-rs"
    oracle_out = run_step("rust-oracle", [str(rust_bin), "oracle"], ROOT).strip()
    if oracle_out != "ORACLE_PASS 6144 4736 1408":
        raise SystemExit(f"Unexpected Rust oracle output: {oracle_out!r}")
    verify_python_rust_parity(rust_bin)
    print(f"RUST CHECKER + PARITY OK ({oracle_out})")

    if not args.skip_lean:
        run_step("lean4-replay", [sys.executable, "-B", str(ROOT / "verify_lean.py")], ROOT)
        print("LEAN 4 REPLAY OK")

    print("RELEASE VERIFICATION PASSED")


if __name__ == "__main__":
    main()
