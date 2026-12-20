# ClassicMate H1 (`classicmate-h1`) Public Launch Kit

Website: **https://classicmate.app**
Repository: **https://github.com/dmae97/classicmate-h1**
Product name: `ClassicMate H1`
License: `ClassicMate Noncommercial License 1.0` (Source Available, free for noncommercial research & learning; commercial license via https://classicmate.app)

> Every draft below explicitly respects Lean FRO trademark guidelines by clarifying that `classicmate-h1` is an independent project by ClassicMate and not an official Lean release.

---

## 1. GitHub Release Notes (`v0.2.0`)

### ClassicMate H1 (`classicmate-h1`) v0.2.0

**ClassicMate** ([https://classicmate.app](https://classicmate.app)) is releasing **ClassicMate H1 (`classicmate-h1`)**, an independent proof and countermodel certificate checker for definite propositional Horn rules with optional replay in **Lean 4**, together with the public reproduction kit for our December 2026 twelve-conjecture `openai/math` audit and ERH blueprint.

#### Highlights
- **Mutually exclusive verifiable answers**: every problem produces either a backward-referenced derivation DAG (`ENTAILS`) or an explicit satisfying countermodel (`DOES_NOT_ENTAIL`) bound to a canonical SHA-256 `H1.2` problem fingerprint.
- **Three-layer independent verification**:
  1. Pure Python standard library reference checker ([h1.py](../h1.py), zero dependencies).
  2. Pure Rust `std` native checker ([rust/](../rust/Cargo.toml), zero external crates) with byte-for-byte parity on certificates and Lean replay files (`--lean-out`).
  3. Lean 4 kernel replay ([Horn.lean](../Horn.lean)) proving `walk_sound`, `proof_sound`, `counterexample_sound`, `exclusive`, and `walk_monotonic_seen`, with strict `#print axioms` policy checks.
- **Exhaustive verification included**: 6,144 small rule subsets cross-checked against Boolean truth tables (`4,736 ENTAILS`, `1,408 DOES_NOT_ENTAIL`, `0` mismatches) in both Python and Rust (`h1-rs oracle`), plus 4 adversarial Lean replay rejections (empty derivation, invalid countermodel, indirect custom axiom backdoor, and `sorryAx`).
- **Public frontier audit kit (`frontier_audit/`)**:
  - 23 ERH blueprint and December 11, 2026 twelve-conjecture H1 certificates & necessity countermodels.
  - 24 bare-`prelude` zero-Mathlib, zero-axiom Lean 4.34.1 frontier core theorems (covering ERH, ABC, Schanuel, Vojta, Zilber-Pink, Leopoldt/Gross-Kuz'min, and corpus soundness) verified with `0` axioms.
  - Pure-stdlib December 11, 2026 twelve-conjecture Comparator manifest audit script reproducing the 4/12 (33.3%) headline specification gap, 0/27 default external checker flags, and 11/11 (100%) `ATG` root blast radius.

#### Scope & Notice
`classicmate-h1` is an independent project by ClassicMate and is not affiliated with Lean FRO or an official Lean language release. It makes no claim of proving the Riemann Hypothesis or any open conjecture independently.

#### License
Free for personal learning and noncommercial research under `ClassicMate Noncommercial License 1.0`. Commercial evaluation, internal business workflows, AI model training/evaluation, SaaS/API hosting, and OEM use require a commercial license from ClassicMate at **https://classicmate.app**.
