# ClassicMate H1 (`classicmate-h1`) · Independent Proof Certificate Checker for Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25383515.svg)](https://doi.org/10.5281/zenodo.25383515)

> **Published by [ClassicMate](https://classicmate.app)** · Website: **https://classicmate.app** · Repo: **https://github.com/dmae97/classicmate-h1**
>
> **Independent research release** · `classicmate-h1` is the public repository for **ClassicMate H1**, a minimal definite-Horn rule language and independent proof/countermodel certificate checker with optional replay in the Lean 4 proof assistant. This project is independent of Lean FRO and is not an official Lean language release.

[ClassicMate (classicmate.app)](https://classicmate.app) · [한국어](README.ko.md) · [Specification](SPEC.md) · [Formal Proofs](Horn.lean) · [License](LICENSE) · [Commercial Licensing](COMMERCIAL.md) · [Launch Kit](docs/LAUNCH_KIT.md)

A policy rule says that a release requires both passing tests and a completed review. What can an independent verifier prove if the review record disappears? ClassicMate H1 produces and checks two mutually exclusive certificates:

- **Derivation (`ENTAILS`)**: an explicit acyclic proof DAG showing how the rules establish the query.
- **Countermodel (`DOES_NOT_ENTAIL`)**: an explicit valuation satisfying every rule while leaving the query false.

Every accepted certificate can be rechecked independently by **three layers**: the pure-stdlib Python reference checker ([h1.py](h1.py)), the zero-dependency Rust native checker ([rust/src/main.rs](rust/src/main.rs)), and the Lean 4 kernel ([Horn.lean](Horn.lean)).

## Quick start (Python stdlib, zero dependencies)

Run from the repository root with Python 3.11 or later:

```sh
python3 h1.py check examples/permit.h1 examples/permit.json
python3 h1.py check examples/missing.h1 examples/missing.json
```

| Input | Verified result | Meaning |
| --- | --- | --- |
| [Two facts](examples/permit.h1) | `ENTAILS` | Both facts satisfy the release rule and derive `MayRelease`. |
| [Review omitted](examples/missing.h1) | `DOES_NOT_ENTAIL` | Setting only `TestsPassed` true satisfies every rule while `MayRelease` remains false. |

Try reusing an old certificate on changed input. The problem fingerprint changes, so the checker prints `REJECTED` and exits with status `1`:

```sh
python3 h1.py check examples/missing.h1 examples/permit.json
```

Facts are assertions supplied by the caller. H1 verifies logical entailment and non-entailment from the given rules; it does not authenticate test runners, sign-offs, or external release permissions.

## Independent Rust native checker (zero external crates)

ClassicMate H1 ships a clean-room pure-Rust `std` implementation in [rust/](rust/Cargo.toml) that matches [SPEC.md](SPEC.md) and [h1.py](h1.py) byte-for-byte:

```sh
cd rust
cargo build --release
./target/release/h1-rs check ../examples/permit.h1 ../examples/permit.json
./target/release/h1-rs check ../examples/missing.h1 ../examples/missing.json
./target/release/h1-rs oracle
```

## Generate a certificate and replay it in Lean 4

```sh
python3 h1.py solve examples/join.h1 > sample.json
python3 h1.py check examples/join.h1 sample.json --lean-out Sample.lean
```

The `--lean-out` path must be new and must not be a symlink. `h1.py check` never executes a proof assistant implicitly. To replay the generated theorem in Lean 4 using the pinned toolchain in [lean-toolchain](lean-toolchain):

```sh
mkdir -p build
lean -DwarningAsError=true -o build/Horn.olean Horn.lean
LEAN_PATH="$PWD/build" lean -DwarningAsError=true Sample.lean
```

Inspect [examples/join.lean](examples/join.lean) to see the encoded rule list, numbered atoms, and theorem checked by Lean 4. Any external proof generator or AI system can emit certificates following [SPEC.md](SPEC.md); checking a certificate never calls the baseline producer.

## Reproduce all checks

```sh
python3 -B -m unittest -v
python3 -B verify_lean.py
(cd rust && RUSTFLAGS="-D warnings" cargo test)
python3 -B scripts/verify_release.py --full
python3 -B math_proofs/verify_math_h1.py
python3 -B frontier_audit/h1_erh/verify_frontier_h1.py
python3 -B frontier_audit/zero_axiom_lean/verify_zero_axiom.py
python3 -B -O frontier_audit/dec11_manifest/audit_dec11_manifest.py
```

- **Python suite**: validates parsing, strict JSON decoding, symlink refusal, statement integrity, CLI exit codes, and all **6,144** truth-table cases (`4,736 ENTAILS`, `1,408 DOES_NOT_ENTAIL`, `0` mismatches).
- **Rust suite**: independently verifies byte-for-byte parity on all examples, strict JSON rejection, and the same **6,144** truth-table cases.
- **Lean 4 replay (`verify_lean.py`)**: compiles [Horn.lean](Horn.lean) with `-DwarningAsError=true`, verifies all four examples, checks `#print axioms` strictly against `{propext, Quot.sound, Classical.choice}`, and confirms rejection of four adversarial corruptions (empty proof, bogus countermodel, indirect custom axiom backdoor, and `sorryAx`).
- **Classical math & December 2026 frontier audit kit (`math_proofs/`, `frontier_audit/`)**:
  - 5 finite classical math theorems ([math_proofs/](math_proofs/verify_math_h1.py): Schur $S(2)=4$, Bézout ideal in $\mathbb{Z}/12\mathbb{Z}$, divisibility lattice $D_{36}$).
  - 23 ERH blueprint and December 11, 2026 twelve-conjecture H1 certificates & minimal necessity countermodels ([frontier_audit/h1_erh/](frontier_audit/h1_erh/verify_frontier_h1.py)).
  - 24 bare-`prelude` zero-Mathlib, zero-axiom Lean 4.34.1 core theorems covering ERH, ABC, Schanuel, Vojta, Zilber-Pink, Leopoldt/Gross-Kuz'min, and corpus soundness ([frontier_audit/zero_axiom_lean/](frontier_audit/zero_axiom_lean/verify_zero_axiom.py)).
  - Standalone pure-stdlib December 11, 2026 twelve-conjecture Comparator manifest audit reproducing the 4/12 (33.3%) headline coverage gap, 0/27 default external checker flags, and 11/11 (100%) `ATG` downstream dependency blast radius ([frontier_audit/dec11_manifest/](frontier_audit/dec11_manifest/audit_dec11_manifest.py)).

## Trust boundary

[Horn.lean](Horn.lean) formally proves soundness for accepted derivations (`proof_sound`), soundness for accepted countermodels (`counterexample_sound`), and mutual exclusion (`exclusive`) over abstract rule lists. Lean 4 rechecks the exported data and reports axioms. Input parsing, JSON decoding, SHA-256 hashing, file binding, baseline search completeness, and the real-world truth of caller-supplied facts lie outside the formal theorems. This release is a focused certificate checker for definite propositional Horn clauses and makes no claim to replace general-purpose mathematics libraries.

## Citation

Archived on Zenodo. To cite every version, use the concept DOI
[10.5281/zenodo.25383515](https://doi.org/10.5281/zenodo.25383515).
For v0.1.1 specifically, use [10.5281/zenodo.25383516](https://doi.org/10.5281/zenodo.25383516).

## License & Commercial Use

**Source available · ClassicMate Noncommercial License 1.0 ([LICENSE](LICENSE)).**

- **Free** for personal learning, independent noncommercial research, and noncommercial education under [LICENSE](LICENSE).
- **Paid commercial license required** before any commercial use, including internal corporate development/CI evaluation, commercial AI model training or evaluation, hosted API/SaaS deployment, customer delivery, consulting, or OEM embedding.
- For commercial licensing inquiries, enterprise agreements, and official updates, visit **[https://classicmate.app](https://classicmate.app)** and review [COMMERCIAL.md](COMMERCIAL.md).
