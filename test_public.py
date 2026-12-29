"""Exercise the on-disk format, rule semantics, and independent truth tables."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import h1

HOME = Path(__file__).resolve().parent
SAMPLES = HOME / "examples"


def example(stem):
    return h1.problem(h1.read_utf8(SAMPLES / (stem + ".h1")))


def run_cli(*args):
    return subprocess.run(
        [sys.executable, "-B", HOME / "h1.py", *args],
        check=False,
        capture_output=True,
        text=True,
        timeout=10,
    )


class PublicTests(unittest.TestCase):
    def test_samples(self):
        for stem in ("permit", "missing", "join", "loop"):
            task = example(stem)
            cert = h1.decode(h1.read_utf8(SAMPLES / (stem + ".json")))
            self.assertEqual(h1.produce(task), cert)
            self.assertEqual(
                h1.module(task, cert), h1.read_utf8(SAMPLES / (stem + ".lean"))
            )
            self.assertEqual("derive" in cert, stem in {"permit", "join"})

    def test_digest_scope(self):
        sample = h1.problem("fact a A\nfact b B\nquery B")
        changed = h1.problem("fact b B\nfact a A\nquery B")
        formatted = h1.problem("fact  a A # note\n fact b  B\n\nquery B\n")
        self.assertEqual(sample.fingerprint(), formatted.fingerprint())
        self.assertNotEqual(sample.fingerprint(), changed.fingerprint())
        with self.assertRaises(ValueError):
            h1.inspect(example("missing"), h1.produce(example("permit")))

    def test_strict_json(self):
        for raw in (
            '{"h1":"a","h1":"a"}',
            '{"x":1,"x":2}',
            "NaN",
            "Infinity",
            "0.0",
            "-0",
            "1e0",
            "1234",
            "[] []",
            "[" * 3000 + "]" * 3000,
        ):
            with self.subTest(raw=raw[:20]), self.assertRaises(ValueError):
                h1.decode(raw)

    def test_keys_and_types(self):
        t = example("permit")
        c = h1.produce(t)
        invalid_certificates: tuple[object, ...] = (
            None,
            {},
            [],
            {"derive": c["derive"]},
            {**c, "true": []},
            {**c, "extra": 0},
            {**c, "derive": None},
            {**c, "derive": [{}]},
        )
        for bad in invalid_certificates:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                h1.inspect(t, bad)

    def test_invalid_steps(self):
        t = example("permit")
        steps = h1.produce(t)["derive"]
        invalid_refs: tuple[object, ...] = (0, True, False, -1, 2, 9, 1.0, "1", None, [])
        bad_last: list[list[object]] = [["allow", 0, n] for n in invalid_refs]
        bad_last += [
            ["allow"],
            ["allow", 0],
            ["allow", 1, 0],
            ["allow", 0, 1, 1],
            ["absent", 0, 1],
        ]
        for proof in [
            [],
            steps[:-1],
            [steps[0]] * 2,
            [["allow", 0, 1]],
            *(steps[:2] + [s] for s in bad_last),
        ]:
            with self.subTest(proof=proof), self.assertRaises(ValueError):
                h1.inspect(t, {"h1": t.fingerprint(), "derive": proof})

    def test_extraneous_step(self):
        t = h1.problem("fact a A\nfact b B\nquery B")
        with self.assertRaisesRegex(ValueError, "unused"):
            h1.inspect(t, {"h1": t.fingerprint(), "derive": [["a"], ["b"]]})

    def test_shared_premise(self):
        t = h1.problem(
            "fact a A\ninfer b A -> B\ninfer c A -> C\ninfer d B C -> D\nquery D"
        )
        self.assertEqual(
            h1.produce(t)["derive"], [["a"], ["b", 0], ["c", 0], ["d", 1, 2]]
        )
        alt = [["a"], ["c", 0], ["b", 0], ["d", 2, 1]]
        self.assertEqual(len(h1.inspect(t, {"h1": t.fingerprint(), "derive": alt})), 4)

    def test_false_assignments(self):
        t = example("loop")
        for bad in (
            [],
            ["A", "A"],
            ["A", "Goal"],
            ["A", "B"],
            ["A", "D"],
            "A",
            [True],
            [["A"]],
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                h1.inspect(t, {"h1": t.fingerprint(), "true": bad})

    def test_nonminimal_countermodel(self):
        t = h1.problem("infer f A -> B\nquery C")
        self.assertEqual(h1.produce(t)["true"], [])
        self.assertEqual(
            h1.inspect(t, {"h1": t.fingerprint(), "true": ["B"]}), frozenset({"B"})
        )

    def test_no_clauses_and_repeated_premises(self):
        self.assertEqual(h1.produce(h1.problem("query Absent"))["true"], [])
        t = h1.problem("infer both X X -> Y\nfact x X\nquery Y")
        self.assertEqual(h1.produce(t)["derive"], [["x"], ["both", 0, 0]])

    def test_invalid_problem(self):
        for raw in (
            "",
            "query P\nquery Q",
            "query P\nfact x X",
            "fact x X\ninfer x X -> Y\nquery X",
            "infer a -> X\nquery P",
            "infer a P Q R -> X\nquery X",
            "fact 2x X\nquery X",
            "query " + "a" * 49,
            "query Ω",
            "query p-q",
            "".join(f"fact x{i} A\n" for i in range(129)) + "query A",
            "".join(f"fact x{i} X{i}\n" for i in range(96)) + "query Z",
        ):
            with self.subTest(raw=raw[:30]), self.assertRaises(ValueError):
                h1.problem(raw)

    def test_full_chain(self):
        t = h1.problem(
            "".join(f"infer r{i} X{i} -> X{i + 1}\n" for i in reversed(range(95)))
            + "fact s X0\nquery X95"
        )
        self.assertEqual(len(h1.produce(t)["derive"]), 96)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp) / "Example.lean"
            for s, expected in [("permit", "ENTAILS"), ("missing", "DOES_NOT_ENTAIL")]:
                src = SAMPLES / (s + ".h1")
                cert = SAMPLES / (s + ".json")
                solved = run_cli("solve", src)
                self.assertEqual(solved.returncode, 0)
                self.assertEqual(
                    json.loads(solved.stdout), h1.decode(h1.read_utf8(cert))
                )
                res = run_cli("check", src, cert)
                self.assertEqual(res.returncode, 0)
                self.assertEqual(res.stdout.split()[0], expected)
            self.assertEqual(
                run_cli(
                    "check", src, SAMPLES / "permit.json", "--lean-out", out
                ).returncode,
                1,
            )
            self.assertFalse(out.exists())
            self.assertEqual(
                run_cli("check", src, cert, "--lean-out", out).returncode, 0
            )
            self.assertEqual(
                run_cli("check", src, cert, "--lean-out", out).returncode, 1
            )
            self.assertEqual(out.read_bytes(), (SAMPLES / "missing.lean").read_bytes())
            for b in (b"\xff", b"#" * 65537):
                out.write_bytes(b)
                with self.assertRaises(ValueError):
                    h1.read_utf8(out)

    def test_truth_tables(self):
        # A bit in each column represents one of eight Boolean valuations.
        col = {"A": 0xAA, "B": 0xCC, "C": 0xF0}
        catalog = [(p, q) for p in ("", "A", "B", "C") for q in col if q != p] + [
            ("AB", "C"),
            ("BC", "A"),
        ]
        rows = []
        for i, (premises, head) in enumerate(catalog):
            body = 255
            for a in premises:
                body &= col[a]
            clause = (
                f"infer r{i} {' '.join(premises)} -> {head}"
                if premises
                else f"fact r{i} {head}"
            )
            rows.append((clause, (255 ^ body) | col[head]))
        positive = negative = 0
        for subset in range(1 << len(rows)):
            models = 255
            source = []
            for j, (line, allowed) in enumerate(rows):
                if subset & (1 << j):
                    source.append(line)
                    models &= allowed
            for goal, truth in col.items():
                expected = models & (255 ^ truth) == 0
                t = h1.problem("\n".join([*source, "query " + goal]))
                cert = h1.decode(json.dumps(h1.produce(t)))
                verdict = h1.inspect(t, cert)
                self.assertEqual(isinstance(verdict, tuple), expected, (subset, goal))
                if expected:
                    positive += 1
                else:
                    val = sum(1 << j for j, a in enumerate(col) if a in verdict)
                    self.assertTrue((1 << val) & models & (255 ^ truth))
                    negative += 1
        self.assertEqual((positive, negative), (4736, 1408))

    def test_symlink_refusal_and_replay_statement_integrity(self):
        t = example("permit")
        c = h1.produce(t)
        valid_lean = h1.module(t, c)
        self.assertEqual(h1.verify_lean_source(t, c, valid_lean), valid_lean)
        tampered = valid_lean.replace("Entails rules 0", "True")
        with self.assertRaises(ValueError):
            h1.verify_lean_source(t, c, tampered)

        with tempfile.TemporaryDirectory() as temp:
            tmp = Path(temp)
            real = tmp / "permit.h1"
            real.write_text(h1.read_utf8(SAMPLES / "permit.h1"), encoding="utf-8")
            link = tmp / "link.h1"
            link.symlink_to(real)
            with self.assertRaises(ValueError):
                h1.read_utf8(link)
            out_link = tmp / "out.lean"
            out_link.symlink_to(tmp / "nonexistent.lean")
            self.assertEqual(
                run_cli("check", real, SAMPLES / "permit.json", "--lean-out", out_link).returncode,
                1,
            )

    def test_non_str_inputs_are_value_errors(self):
        for bad in (None, 123, b"fact a A\nquery A\n", ["fact a A"]):
            with self.assertRaises(ValueError):
                h1.problem(bad)
            with self.assertRaises(ValueError):
                h1.decode(bad)

    def test_lean_out_rejections_name_the_file_like_rust(self):
        with tempfile.TemporaryDirectory() as temp:
            tmp = Path(temp)
            src, cert = SAMPLES / "permit.h1", SAMPLES / "permit.json"
            exist = tmp / "exist.lean"
            exist.write_text("keep", encoding="utf-8")
            dangling = tmp / "dangling.lean"
            dangling.symlink_to(tmp / "nowhere.lean")
            cases = {
                exist: f"REJECTED {exist}: refusing to overwrite existing path or symlink\n",
                dangling: f"REJECTED {dangling}: symlinks are not permitted\n",
            }
            for out, expected in cases.items():
                res = run_cli("check", src, cert, "--lean-out", out)
                self.assertEqual(res.returncode, 1)
                self.assertEqual(res.stderr, expected)
            self.assertEqual(exist.read_text(encoding="utf-8"), "keep")
            self.assertFalse((tmp / "nowhere.lean").exists())

    def test_lean_out_flag_cannot_swallow_another_flag(self):
        self.assertEqual(
            run_cli("check", SAMPLES / "permit.h1", SAMPLES / "permit.json", "--lean-out", "--unknown-flag").returncode,
            2,
        )

    def test_abbreviated_lean_export_flag_is_rejected_without_writing(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp) / "out.lean"
            result = run_cli(
                "check", SAMPLES / "permit.h1", SAMPLES / "permit.json", "--lean-o", out,
            )
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertFalse(out.exists())

    def test_repeated_lean_export_flag_is_rejected_without_writing(self):
        with tempfile.TemporaryDirectory() as temp:
            first = Path(temp) / "first.lean"
            second = Path(temp) / "second.lean"
            result = run_cli(
                "check", SAMPLES / "permit.h1", SAMPLES / "permit.json",
                "--lean-out", first, f"--lean-out={second}",
            )
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertFalse(first.exists())
            self.assertFalse(second.exists())



    def test_failed_write_leaves_no_partial_file(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp) / "out.lean"
            # A lone surrogate fails inside stream.write, after O_EXCL created the file.
            with self.assertRaises(UnicodeEncodeError):
                h1._write_new_utf8(out, "theorem x\n\ud800")
            self.assertFalse(out.exists(), "a failed write must not leave a partial artifact")
            h1._write_new_utf8(out, "ok\n")  # path is reusable after the failure
            self.assertEqual(out.read_text(encoding="utf-8"), "ok\n")

    def test_input_rejections_name_the_offending_file(self):
        """`check TASK CERT` must say which input failed, identically in Python and Rust."""
        rust = HOME / "rust" / "target" / "release" / "h1-rs"
        clis = {"python": [sys.executable, "-B", str(HOME / "h1.py")]}
        if rust.exists():
            clis["rust"] = [str(rust)]
        task = HOME / "examples" / "permit.h1"
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            bad = {
                "directory": root / "dir_cert",
                "oversize": root / "big_cert.json",
                "invalid_utf8": root / "latin1_cert.json",
                "symlink": root / "link_cert.json",
            }
            bad["directory"].mkdir()
            bad["oversize"].write_bytes(b" " * (64 * 1024 + 1))
            bad["invalid_utf8"].write_bytes(b'{"h1":"\xff"}')
            bad["symlink"].symlink_to(HOME / "examples" / "permit.json")
            for label, cli in clis.items():
                for kind, path in bad.items():
                    with self.subTest(cli=label, kind=kind):
                        proc = subprocess.run(
                            [*cli, "check", str(task), str(path)], capture_output=True, text=True, check=False
                        )
                        self.assertEqual(proc.returncode, 1, proc.stderr)
                        self.assertIn("REJECTED", proc.stderr)
                        self.assertIn(path.name, proc.stderr, "error must name the failing input")

    def test_blank_output_paths_are_rejected_without_creating_files(self):
        """Empty or whitespace-only --lean-out values fail closed in every public CLI."""
        rust = HOME / "rust" / "target" / "release" / "h1-rs"
        clis = {"python": [sys.executable, "-B", str(HOME / "h1.py")]}
        if rust.exists():
            clis["rust"] = [str(rust)]
        task, cert = HOME / "examples" / "permit.h1", HOME / "examples" / "permit.json"
        for label, cli in clis.items():
            for blank in ("", "   ", "\t"):
                with self.subTest(cli=label, path=repr(blank)), tempfile.TemporaryDirectory() as temp:
                    proc = subprocess.run(
                        [*cli, "check", str(task), str(cert), f"--lean-out={blank}"],
                        capture_output=True, text=True, check=False, cwd=temp,
                    )
                    self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                    self.assertIn("REJECTED", proc.stderr)
                    self.assertEqual(os.listdir(temp), [], "no file may be created")

    @unittest.skipUnless(os.name == "posix", "RLIMIT_FSIZE is POSIX-only")
    def test_cli_write_failure_rejects_and_leaves_no_partial_file(self):
        """Real entry points under a 0-byte file-size limit: REJECTED, exit 1, nothing left behind."""
        rust = HOME / "rust" / "target" / "release" / "h1-rs"
        clis = {"python": [sys.executable, "-B", str(HOME / "h1.py")]}
        if rust.exists():
            clis["rust"] = [str(rust)]
        task, cert = HOME / "examples" / "permit.h1", HOME / "examples" / "permit.json"
        for label, cli in clis.items():
            with self.subTest(cli=label), tempfile.TemporaryDirectory() as temp:
                out = Path(temp) / "out.lean"
                proc = subprocess.run(
                    ["sh", "-c", "trap '' XFSZ; ulimit -f 0; exec \"$@\"", "_",
                     *cli, "check", str(task), str(cert), "--lean-out", str(out)],
                    capture_output=True, text=True, check=False,
                )
                self.assertEqual(proc.returncode, 1, proc.stderr)
                self.assertIn("REJECTED", proc.stderr)
                self.assertFalse(out.exists(), f"{label} left a partial --lean-out file")

    def test_tracked_python_imports_only_tracked_or_installed_modules(self):
        """A clean checkout must run: tracked code may not import git-ignored local modules."""
        import ast
        import importlib.util

        listed = subprocess.run(
            ["git", "-C", HOME, "ls-files", "-z", "*.py"], capture_output=True, check=False
        )
        if listed.returncode != 0:
            self.skipTest("not a git checkout")
        tracked = [p for p in listed.stdout.decode("utf-8").split("\0") if p]
        tracked_modules = {Path(p).stem for p in tracked}
        offenders = []
        for rel in tracked:
            tree = ast.parse((HOME / rel).read_text(encoding="utf-8"), filename=rel)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    names = [a.name for a in node.names]
                elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                    names = [node.module]
                else:
                    continue
                for name in names:
                    top = name.split(".")[0]
                    if top in tracked_modules or top in sys.stdlib_module_names:
                        continue
                    local = HOME / (top + ".py")
                    if local.exists() or importlib.util.find_spec(top) is None:
                        offenders.append(f"{rel}:{node.lineno} imports {top}")
        self.assertEqual(offenders, [], "imports that a fresh clone cannot resolve")


class ZenodoMetadataTests(unittest.TestCase):
    """`.zenodo.json` drives the permanent DOI record, so it is checked like code."""

    def setUp(self):
        self.meta = json.loads((HOME / ".zenodo.json").read_text(encoding="utf-8"))

    def test_required_fields(self):
        self.assertEqual(self.meta["upload_type"], "software")
        self.assertEqual(self.meta["access_right"], "open")
        self.assertTrue(self.meta["title"].strip())
        self.assertTrue(self.meta["description"].strip())
        self.assertTrue(self.meta["creators"])
        for creator in self.meta["creators"]:
            self.assertTrue(creator["name"].strip())

    def test_license_is_noncommercial_not_an_open_default(self):
        # Without an explicit id Zenodo guesses from LICENSE; this repo is NC-only.
        self.assertEqual(self.meta["license"], "other-nc")

    def test_release_tag_is_the_single_version_source(self):
        # Zenodo falls back to the release tag, so the tag and Cargo.toml must match.
        self.assertNotIn("version", self.meta)
        cargo = (HOME / "rust" / "Cargo.toml").read_text(encoding="utf-8")
        self.assertRegex(cargo, r'(?m)^version = "\d+\.\d+\.\d+"$')



RUST_BIN = HOME / "rust" / "target" / "release" / "h1-rs"


@unittest.skipUnless(RUST_BIN.exists(), "build rust/ with `cargo build --release` first")
class DifferentialParityTests(unittest.TestCase):
    """Seeded Python<->Rust differential fuzz: identical exit status and stdout."""

    ATOMS = ("a", "b", "c", "d", "g")

    def _run(self, cli, *args):
        proc = subprocess.run([*cli, *map(str, args)], capture_output=True, check=False, timeout=30)
        return proc.returncode, proc.stdout

    def _task(self, rng):
        lines = [f"fact f{i} {rng.choice(self.ATOMS)}" for i in range(rng.randint(0, 3))]
        for i in range(rng.randint(0, 5)):
            ins = " ".join(rng.choice(self.ATOMS) for _ in range(rng.randint(1, 3)))
            lines.append(f"infer r{i} {ins} -> {rng.choice(self.ATOMS)}")
        rng.shuffle(lines)
        sep = rng.choice(["\n", "\r\n", "\v", "\f", "\x1c", "\x85", "\u2028", "\r"])
        return sep.join([*lines, "query g"]) + rng.choice(["", sep])

    def _witness(self, rng, task):
        if rng.random() < 0.3:
            return h1.produce(task)
        labels = [c.label for c in task.clauses] + ["nope"]
        arity = {c.label: len(c.inputs) for c in task.clauses}
        steps = []
        for n in range(rng.randint(0, 6)):
            lab = rng.choice(labels)
            refs = [
                rng.choice([-1, n, True, 1.0, "0", 2**64]) if rng.random() < 0.05 else rng.randint(0, max(n - 1, 0))
                for _ in range(arity.get(lab, 0) + (rng.random() < 0.1))
            ]
            steps.append([lab, *refs])
        return {"h1": task.fingerprint(), "derive": steps}

    def test_solve_and_check_agree_on_seeded_corpus(self):
        import random

        rng = random.Random(20261221)
        py = [sys.executable, "-B", HOME / "h1.py"]
        rs = [RUST_BIN]
        accepted = 0
        with tempfile.TemporaryDirectory() as temp:
            hp, jp = Path(temp) / "t.h1", Path(temp) / "w.json"
            for case in range(150):
                text = self._task(rng)
                hp.write_text(text, encoding="utf-8", newline="")
                expected = self._run(py, "solve", hp)
                self.assertEqual(self._run(rs, "solve", hp), expected, f"solve case {case}: {text!r}")
                try:
                    task = h1.problem(text)
                except ValueError:
                    continue
                jp.write_text(json.dumps(self._witness(rng, task)), encoding="utf-8")
                expected = self._run(py, "check", hp, jp)
                accepted += expected[0] == 0
                self.assertEqual(self._run(rs, "check", hp, jp), expected, f"check case {case}: {text!r}")
        self.assertGreater(accepted, 0, "corpus must exercise the accepting path")

    def test_lean_out_rejection_stderr_is_identical(self):
        with tempfile.TemporaryDirectory() as temp:
            tmp = Path(temp)
            src, cert = SAMPLES / "permit.h1", SAMPLES / "permit.json"
            exist = tmp / "exist.lean"
            exist.write_text("keep", encoding="utf-8")
            dangling = tmp / "dangling.lean"
            dangling.symlink_to(tmp / "nowhere.lean")
            for out in (exist, dangling):
                outs = [
                    subprocess.run([*cli, "check", src, cert, "--lean-out", out], capture_output=True, check=False)
                    for cli in ([sys.executable, "-B", HOME / "h1.py"], [RUST_BIN])
                ]
                with self.subTest(out=out.name):
                    self.assertEqual(outs[0].returncode, 1)
                    self.assertEqual((outs[1].returncode, outs[1].stderr), (1, outs[0].stderr))


if __name__ == "__main__":
    unittest.main()
