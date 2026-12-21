"""Public release verifier for ClassicMate H1 (classicmate-h1).

Checks SHA256SUMS integrity, Python unit tests, independent Rust checker tests
and Python-vs-Rust byte parity, plus optional Lean 4 formal replay verification.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import h1

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
EXCLUDED_TOP_DIRS = {
    ".git",
    "__pycache__",
    "build",
    "evidence",
    # Local agent/tool caches: never part of the public release.
    ".omk",
    ".hypothesis",
    ".ruff_cache",
    ".pytest_cache",
    ".mypy_cache",
}
EXCLUDED_SUFFIXES = (".olean", ".pyc", ".pyo", ".tmp")
_GLOB_CHARS = frozenset("*?[!\\")


def local_private_paths(root: Path) -> frozenset[str]:
    """Repo-relative paths that git ignores, so they never enter the release manifest.

    Asks git itself, which honours every ignore source (``.gitignore``,
    ``.git/info/exclude`` and ``core.excludesFile``) without naming any private
    file in public source. Without a usable git checkout, fall back to the
    literal file paths listed in ``.git/info/exclude``.
    """
    if (root / ".git").exists():
        proc = subprocess.run(
            ["git", "-C", str(root), "ls-files", "-z", "--others", "--ignored", "--exclude-standard"],
            capture_output=True,
            check=False,
        )
        if proc.returncode == 0:
            return frozenset(p.decode("utf-8") for p in proc.stdout.split(b"\0") if p)
    exclude = root / ".git" / "info" / "exclude"
    if not exclude.is_file() or exclude.is_symlink():
        return frozenset()
    paths: set[str] = set()
    for raw in exclude.read_text(encoding="utf-8").splitlines():
        line = raw.strip().lstrip("/")
        if line and not line.startswith("#") and not line.endswith("/") and not (_GLOB_CHARS & set(line)):
            paths.add(line)
    return frozenset(paths)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def collect_release_files(root: Path | None = None) -> list[str]:
    base_root = h1.reject_symlink_ancestors(root or ROOT, "root")
    private = local_private_paths(base_root)
    rel_files: list[str] = []
    for dirpath, dirnames, filenames in os.walk(base_root, followlinks=False):
        rel_dir = Path(dirpath).relative_to(base_root)
        # Prune ignored/build directories deterministically.
        kept_dirs: list[str] = []
        for d in sorted(dirnames):
            full_d = Path(dirpath) / d
            if full_d.is_symlink():
                continue
            if rel_dir == Path(".") and d in EXCLUDED_TOP_DIRS:
                continue
            if rel_dir == Path("rust") and d == "target":
                continue
            if d == "__pycache__":
                continue
            kept_dirs.append(d)
        dirnames[:] = kept_dirs
        for fname in sorted(filenames):
            if fname in {"SHA256SUMS", ".DS_Store"} or fname.endswith(EXCLUDED_SUFFIXES):
                continue
            full_f = Path(dirpath) / fname
            if full_f.is_symlink() or not full_f.is_file():
                continue
            rel_posix = (rel_dir / fname).as_posix() if rel_dir != Path(".") else fname
            if rel_posix in private:
                continue
            rel_files.append(rel_posix)
    rel_files.sort()
    return rel_files


def write_sha256sums(sums_path: Path | None = None, root: Path | None = None) -> int:
    base_root = h1.reject_symlink_ancestors(root or ROOT, "root")
    manifest = h1.reject_symlink_ancestors(
        sums_path or (base_root / "SHA256SUMS"), "SHA256SUMS"
    )
    rel_files = collect_release_files(base_root)
    lines = [f"{sha256_file(base_root / rel)}  {rel}" for rel in rel_files]
    manifest.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return verify_sha256sums(manifest, base_root)


def verify_sha256sums(
    sums_path: Path | None = None,
    root: Path | None = None,
    *,
    check_completeness: bool = True,
) -> int:
    base_root = h1.reject_symlink_ancestors(root or ROOT, "root")
    manifest = h1.reject_symlink_ancestors(
        sums_path or (base_root / "SHA256SUMS"), "SHA256SUMS"
    )
    if not manifest.is_file():
        raise SystemExit(f"Missing SHA256SUMS: {manifest}")
    checked = 0
    seen: set[str] = set()
    for lineno, raw in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            raise SystemExit(f"SHA256SUMS line {lineno}: malformed entry")
        expected, rel = parts
        if not HEX64_RE.fullmatch(expected):
            raise SystemExit(f"SHA256SUMS line {lineno}: invalid sha256 hex digest")
        rel_path = Path(rel)
        if (
            not rel
            or rel_path.is_absolute()
            or rel.startswith(("/", "\\"))
            or "\\" in rel
            or ".." in rel_path.parts
            or "\x00" in rel
            or rel_path.as_posix() != rel
        ):
            raise SystemExit(f"SHA256SUMS line {lineno}: unsafe or non-canonical relative path {rel!r}")
        if rel in seen:
            raise SystemExit(f"SHA256SUMS line {lineno}: duplicate entry {rel!r}")
        seen.add(rel)
        try:
            target = h1.reject_symlink_ancestors(base_root / rel_path, f"SHA256SUMS:{rel}")
        except ValueError as err:
            raise SystemExit(f"SHA256SUMS line {lineno}: {err}") from err
        if not target.is_relative_to(base_root) or not target.is_file():
            raise SystemExit(f"SHA256SUMS line {lineno}: missing or escaping regular file {rel}")
        actual = sha256_file(target)
        if actual != expected:
            raise SystemExit(f"SHA256SUMS mismatch for {rel}: expected {expected}, got {actual}")
        checked += 1
    if checked == 0:
        raise SystemExit("SHA256SUMS is empty")
    if check_completeness:
        expected_files = set(collect_release_files(base_root))
        if manifest.is_relative_to(base_root):
            expected_files.discard(manifest.relative_to(base_root).as_posix())
        omitted = sorted(expected_files - seen)
        if omitted:
            raise SystemExit(f"SHA256SUMS missing public release files: {omitted[:10]}")
        unexpected = sorted(seen - expected_files)
        if unexpected:
            raise SystemExit(f"SHA256SUMS contains excluded or unexpected entries: {unexpected[:10]}")
    return checked


def run_step(label: str, cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> str:
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise SystemExit(
            f"[{label}] failed (exit {proc.returncode})\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc.stdout


def verify_rust_zero_external_crates(root: Path | None = None) -> dict[str, Any]:
    """Verify rust/Cargo.toml has empty dependencies and rust/Cargo.lock contains only classicmate-h1."""
    base_root = h1.reject_symlink_ancestors(root or ROOT, "root")
    cargo_toml = h1.reject_symlink_ancestors(base_root / "rust" / "Cargo.toml", "Cargo.toml")
    cargo_lock = h1.reject_symlink_ancestors(base_root / "rust" / "Cargo.lock", "Cargo.lock")
    if not cargo_toml.is_file() or not cargo_lock.is_file():
        raise SystemExit("Missing rust/Cargo.toml or rust/Cargo.lock")

    in_dep_section = False
    found_dep_header = False
    dep_entries: list[str] = []
    for raw in cargo_toml.read_text(encoding="utf-8").splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        if line.startswith("[") and line.endswith("]"):
            sec = line[1:-1].strip()
            parts = [p.strip() for p in sec.split(".")]
            dep_keys = {"dependencies", "dev-dependencies", "build-dependencies"}
            if any(p in dep_keys for p in parts):
                in_dep_section = True
                # Subtables like [dependencies.foo] declare a dependency even if body is empty.
                if parts[-1] not in dep_keys:
                    dep_entries.append(f"[{sec}]")
            else:
                in_dep_section = False
            if sec == "dependencies":
                found_dep_header = True
            continue
        if in_dep_section:
            dep_entries.append(line)
    if not found_dep_header or dep_entries:
        raise SystemExit(f"Rust Cargo.toml has unexpected dependencies: {dep_entries}")

    packages: list[str] = []
    external_sources: list[str] = []
    cur_pkg = False
    for raw in cargo_lock.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if line == "[[package]]":
            cur_pkg = True
            continue
        if cur_pkg and line.startswith("name = "):
            packages.append(line.split("=", 1)[1].strip().strip('"'))
        elif cur_pkg and line.startswith(("source = ", "checksum = ")):
            external_sources.append(line)
    if packages != ["classicmate-h1"] or external_sources:
        raise SystemExit(f"Rust Cargo.lock unexpected packages/sources: {packages} / {external_sources}")
    return {"verified": True, "packages": packages, "external_crates": 0}


def _strip_yaml_scalar(val: str) -> str:
    s = val.strip()
    if s.startswith(("'", '"')) and len(s) >= 2 and s[-1] == s[0]:
        return s[1:-1]
    if " #" in s:
        s = s.split(" #", 1)[0].strip()
    return s


def _is_yaml_block_scalar(val: str) -> bool:
    head = val.split("#", 1)[0].strip()
    return head in ("|", "|-", "|+", ">", ">-", ">+")


def parse_ci_workflow_jobs(workflow_path: Path | None = None) -> dict[str, Any]:
    """Parse .github/workflows/ci.yml deterministically using stdlib only (jobs, steps, permissions, run blocks)."""
    wf = h1.reject_symlink_ancestors(
        workflow_path or (ROOT / ".github" / "workflows" / "ci.yml"), "ci.yml"
    )
    if not wf.is_file():
        raise SystemExit(f"Missing CI workflow: {wf}")
    lines = wf.read_text(encoding="utf-8").splitlines()

    permissions: dict[str, str] = {}
    jobs: dict[str, dict[str, Any]] = {}
    section: str | None = None
    cur_job: str | None = None
    in_steps = False
    in_job_perms = False
    cur_step: dict[str, Any] | None = None

    def _consume_block(start_idx: int, parent_indent: int) -> tuple[str, int]:
        block_lines: list[str] = []
        j = start_idx
        block_indent: int | None = None
        while j < len(lines):
            braw = lines[j]
            if not braw.strip():
                block_lines.append("")
                j += 1
                continue
            bind = len(braw) - len(braw.lstrip(" "))
            if bind <= parent_indent:
                break
            if block_indent is None:
                block_indent = bind
            block_lines.append(braw[block_indent:])
            j += 1
        return "\n".join(block_lines).strip(), j

    i = 0
    while i < len(lines):
        raw = lines[i]
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            i += 1
            continue
        indent = len(raw) - len(raw.lstrip(" "))
        if indent == 0:
            cur_job = None
            in_steps = False
            in_job_perms = False
            cur_step = None
            head = stripped.split("#", 1)[0].strip()
            if head == "permissions:":
                section = "permissions"
            elif head == "jobs:":
                section = "jobs"
            else:
                section = None
            i += 1
            continue

        if section == "permissions" and indent == 2 and ":" in stripped:
            k, v = stripped.split(":", 1)
            permissions[k.strip()] = _strip_yaml_scalar(v)
            i += 1
            continue

        if section == "jobs":
            if indent == 2 and stripped.split("#", 1)[0].strip().endswith(":"):
                cur_job = stripped.split("#", 1)[0].strip()[:-1].strip()
                jobs[cur_job] = {"runs_on": "", "permissions": {}, "steps": []}
                in_steps = False
                in_job_perms = False
                cur_step = None
                i += 1
                continue
            if cur_job is not None and indent == 4:
                head4 = stripped.split("#", 1)[0].strip()
                in_job_perms = False
                if head4.startswith("runs-on:"):
                    jobs[cur_job]["runs_on"] = _strip_yaml_scalar(stripped.split(":", 1)[1])
                elif head4.startswith("permissions:"):
                    val4 = _strip_yaml_scalar(stripped.split(":", 1)[1])
                    if val4:
                        jobs[cur_job]["permissions"]["_all"] = val4
                    else:
                        in_job_perms = True
                elif head4 == "steps:":
                    in_steps = True
                    cur_step = None
                i += 1
                continue
            if cur_job is not None and in_job_perms and indent == 6 and ":" in stripped:
                k, v = stripped.split(":", 1)
                jobs[cur_job]["permissions"][k.strip()] = _strip_yaml_scalar(v)
                i += 1
                continue
            if cur_job is not None and in_steps:
                if indent == 6 and stripped.startswith("- "):
                    cur_step = {"name": "", "uses": "", "working_directory": "", "run": ""}
                    jobs[cur_job]["steps"].append(cur_step)
                    rest = stripped[2:].strip()
                    if ":" in rest:
                        k, v = rest.split(":", 1)
                        k = k.strip().replace("-", "_")
                        if k == "run" and _is_yaml_block_scalar(v):
                            cur_step["run"], i = _consume_block(i + 1, 6)
                            continue
                        if k in cur_step:
                            cur_step[k] = _strip_yaml_scalar(v)
                    i += 1
                    continue
                if cur_step is not None and indent == 8 and ":" in stripped:
                    k, v = stripped.split(":", 1)
                    k = k.strip().replace("-", "_")
                    if k == "run" and _is_yaml_block_scalar(v):
                        cur_step["run"], i = _consume_block(i + 1, 8)
                        continue
                    if k in cur_step:
                        cur_step[k] = _strip_yaml_scalar(v)
                    i += 1
                    continue
        i += 1

    perms_ro = permissions == {"contents": "read"}
    for jname, jdata in jobs.items():
        jperms = jdata.get("permissions") or {}
        if jperms and any(v != "read" for v in jperms.values()):
            perms_ro = False
            raise SystemExit(f"CI job {jname} elevates permissions: {jperms}")
    if not perms_ro:
        raise SystemExit(f"CI workflow permissions not read-only: {permissions}")
    for req_job in ("python-and-rust", "lean4-replay"):
        if req_job not in jobs or len([s for s in jobs[req_job]["steps"] if s["run"]]) < 3:
            raise SystemExit(f"CI workflow missing required job/steps: {req_job}")
    for jname, jdata in jobs.items():
        for step in jdata["steps"]:
            uses = step.get("uses", "")
            if uses and "@" not in uses:
                raise SystemExit(f"CI job {jname} has unpinned action: {uses}")
    return {"permissions_read_only": perms_ro, "jobs": jobs}


def verify_clean_ci_checkout(root: Path | None = None) -> dict[str, Any]:
    """Parse .github/workflows/ci.yml verbatim and run ALL CI jobs in fresh checkouts that contain only the manifested release files."""
    base_root = h1.reject_symlink_ancestors(root or ROOT, "root")
    count = verify_sha256sums(base_root / "SHA256SUMS", base_root, check_completeness=True)
    wf = parse_ci_workflow_jobs(base_root / ".github" / "workflows" / "ci.yml")
    rel_files = [
        line.split("  ", 1)[1]
        for line in (base_root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]

    # Fresh CI environment: drop user-local tool dirs and Lean search paths so only the toolchain CI installs is visible.
    real_home = Path.home()
    local_bin = str((real_home / ".local" / "bin").resolve())
    path_parts = [
        p for p in os.environ.get("PATH", "").split(os.pathsep)
        if p and Path(p).resolve() != Path(local_bin)
    ]
    base_ci_env = {
        k: v
        for k, v in os.environ.items()
        if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"}
    }
    base_ci_env["PATH"] = os.pathsep.join(path_parts)
    base_ci_env["ELAN_HOME"] = os.environ.get("ELAN_HOME") or str(real_home / ".elan")
    base_ci_env["CARGO_HOME"] = os.environ.get("CARGO_HOME") or str(real_home / ".cargo")
    base_ci_env["RUSTUP_HOME"] = os.environ.get("RUSTUP_HOME") or str(real_home / ".rustup")

    # Verify required pinned Lean toolchains exist locally by exact toolchain name match.
    installed_tc_lines = {
        ln.strip().split()[0]
        for ln in run_step("elan-toolchains", ["elan", "toolchain", "list"], base_root, env=base_ci_env).splitlines()
        if ln.strip()
    }
    for tc_file in (base_root / "lean-toolchain", base_root / "frontier_audit" / "zero_axiom_lean" / "lean-toolchain"):
        pinned = tc_file.read_text(encoding="utf-8").strip()
        if pinned not in installed_tc_lines:
            raise SystemExit(f"Pinned Lean toolchain not installed locally: {pinned} (found {sorted(installed_tc_lines)})")

    def _stage_clean_copy(dst: Path) -> None:
        dst.mkdir(parents=True, exist_ok=True)
        for rel in [*rel_files, "SHA256SUMS"]:
            src = base_root / rel
            out = dst / rel
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, out)

    def _filter_network_install_lines(script: str) -> str:
        kept: list[str] = []
        for ln in script.splitlines():
            s = ln.strip()
            is_net_install = (
                s.startswith("curl -sSf https://raw.githubusercontent.com/leanprover/elan")
                or '>> "$GITHUB_PATH"' in s
                or 'elan" toolchain install ' in s
                or "elan toolchain install " in s
            )
            if is_net_install:
                if "&&" in s or ";" in s:
                    raise SystemExit(f"Refusing to skip chained network-install CI line: {s!r}")
                continue
            kept.append(ln)
        return "\n".join(kept).strip()

    steps_executed: dict[str, int] = {}
    with tempfile.TemporaryDirectory(prefix="h1_clean_ci_") as td:
        tmp = Path(td)
        fake_home = tmp / "clean_home"
        fake_home.mkdir()
        ci_env = {**base_ci_env, "HOME": str(fake_home)}

        for job_name, job_data in wf["jobs"].items():
            job_dir = tmp / f"job_{job_name}"
            _stage_clean_copy(job_dir)
            ran = 0
            for idx, step in enumerate(job_data["steps"], start=1):
                raw_run = step.get("run", "").strip()
                if not raw_run:
                    continue
                filtered = _filter_network_install_lines(raw_run)
                if not filtered:
                    continue
                wd = job_dir / step["working_directory"] if step.get("working_directory") else job_dir
                run_step(
                    f"ci-{job_name}-step{idx}",
                    ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", filtered],
                    wd,
                    env=ci_env,
                )
                ran += 1
            if ran == 0:
                raise SystemExit(f"No executable steps ran for CI job {job_name}")
            steps_executed[job_name] = ran

    return {
        "verified": True,
        "public_files_copied": count,
        "python_and_rust_job_ok": steps_executed.get("python-and-rust", 0) >= 3,
        "lean4_replay_job_ok": steps_executed.get("lean4-replay", 0) >= 2,
        "jobs_executed": sorted(steps_executed.keys()),
        "steps_executed": steps_executed,
        "workflow_yaml_parsed": True,
    }


def verify_python_rust_parity(rust_bin: Path) -> None:
    examples = ROOT / "examples"
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        for stem in ("permit", "missing", "join", "loop"):
            h1_file = examples / f"{stem}.h1"
            json_file = examples / f"{stem}.json"
            py_solve = run_step(
                f"py-solve-{stem}", [sys.executable, "-B", str(ROOT / "h1.py"), "solve", str(h1_file)], ROOT
            )
            rs_solve = run_step(f"rs-solve-{stem}", [str(rust_bin), "solve", str(h1_file)], ROOT)
            if py_solve != rs_solve:
                raise SystemExit(f"Python vs Rust solve output mismatch on {stem}")

            py_lean = work / f"{stem}_py.lean"
            rs_lean = work / f"{stem}_rs.lean"
            py_check = run_step(
                f"py-check-{stem}",
                [
                    sys.executable,
                    "-B",
                    str(ROOT / "h1.py"),
                    "check",
                    str(h1_file),
                    str(json_file),
                    "--lean-out",
                    str(py_lean),
                ],
                ROOT,
            )
            rs_check = run_step(
                f"rs-check-{stem}",
                [
                    str(rust_bin),
                    "check",
                    str(h1_file),
                    str(json_file),
                    "--lean-out",
                    str(rs_lean),
                ],
                ROOT,
            )
            if py_check != rs_check:
                raise SystemExit(f"Python vs Rust check output mismatch on {stem}")
            if py_lean.read_bytes() != rs_lean.read_bytes():
                raise SystemExit(f"Python vs Rust Lean module mismatch on {stem}")



def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 replay step.")
    parser.add_argument("--skip-sums", action="store_true", help="Skip SHA256SUMS check.")
    parser.add_argument(
        "--write-sums",
        action="store_true",
        help="Deterministically regenerate SHA256SUMS from checked-in release files and exit.",
    )
    parser.add_argument(
        "--full",
        action="store_true",
        help="Also run math_proofs and all frontier_audit suites.",
    )
    parser.add_argument(
        "--simulate-ci",
        action="store_true",
        help="Reproduce both GitHub Actions CI jobs in fresh isolated public-file checkouts and exit.",
    )
    args = parser.parse_args()

    if args.write_sums:
        count = write_sha256sums()
        print(f"SHA256SUMS WRITTEN AND VERIFIED ({count} files)")
        return

    if args.simulate_ci:
        ci_res = verify_clean_ci_checkout()
        print(
            f"CLEAN CI DUAL-JOB SIMULATION PASSED ({ci_res['public_files_copied']} public files; "
            f"python-and-rust=OK, lean4-replay=OK)"
        )
        return

    if not args.skip_sums:
        count = verify_sha256sums()
        print(f"SHA256SUMS OK ({count} files)")

    run_step("python-unittest", [sys.executable, "-B", "-m", "unittest", "-v"], ROOT)
    print("PYTHON UNITTEST OK")

    rust_dir = ROOT / "rust"
    rust_env = {**os.environ, "RUSTFLAGS": "-D warnings"}
    run_step("rust-test", ["cargo", "test"], rust_dir, env=rust_env)
    run_step("rust-build", ["cargo", "build", "--release"], rust_dir, env=rust_env)
    rust_bin = rust_dir / "target" / "release" / "h1-rs"
    oracle_out = run_step("rust-oracle", [str(rust_bin), "oracle"], ROOT).strip()
    if oracle_out != "ORACLE_PASS 6144 4736 1408":
        raise SystemExit(f"Unexpected Rust oracle output: {oracle_out!r}")

    verify_python_rust_parity(rust_bin)
    print(f"RUST CHECKER + PARITY OK ({oracle_out})")

    if not args.skip_lean:
        run_step("lean4-replay", [sys.executable, "-B", str(ROOT / "verify_lean.py")], ROOT)
        print("LEAN 4 REPLAY OK")

    if args.full:
        lean_flag = ["--skip-lean"] if args.skip_lean else []
        zres = verify_rust_zero_external_crates()
        print(f"RUST ZERO-EXTERNAL-CRATES OK ({zres['packages']})")
        wf_parsed = parse_ci_workflow_jobs()
        print(f"CI WORKFLOW YAML OK ({len(wf_parsed['jobs'])} jobs, permissions=read)")
        run_step(
            "math-proofs",
            [sys.executable, "-B", str(ROOT / "math_proofs" / "verify_math_h1.py"), *lean_flag],
            ROOT,
        )
        run_step(
            "frontier-h1",
            [sys.executable, "-B", str(ROOT / "frontier_audit" / "h1_erh" / "verify_frontier_h1.py"), *lean_flag],
            ROOT,
        )
        if not args.skip_lean:
            run_step(
                "zero-axiom-lean",
                [sys.executable, "-B", str(ROOT / "frontier_audit" / "zero_axiom_lean" / "verify_zero_axiom.py")],
                ROOT,
            )
        run_step(
            "dec11-manifest",
            [sys.executable, "-B", "-O", str(ROOT / "frontier_audit" / "dec11_manifest" / "audit_dec11_manifest.py")],
            ROOT,
        )
        print("FULL FRONTIER + MATH SUITES OK")

    print("RELEASE VERIFICATION PASSED")


if __name__ == "__main__":
    main()
