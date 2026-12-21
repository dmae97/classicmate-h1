# Frontier Audit Reproduction Kit (December 2026 Twelve-Conjecture Drop & ERH Blueprint)

This directory contains the public, self-contained verification artifacts accompanying the ClassicMate independent audit of the December 11, 2026 `openai/math` twelve-preprint release (commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, Families 382--384).

We make no claim of proving the Riemann Hypothesis or any open conjecture independently. These artifacts reproduce three public verification surfaces:

1. **`h1_erh/` (23 ClassicMate H1 certificates & necessity countermodels)**
   - `top_level/` (9 cases): top-level ERH comparison contradiction, Dedekind-to-RH/GRH/ERH/Hecke/Artin specialization, full pipeline, and 6 minimal pillar-necessity countermodels.
   - `deep_and_corpus/` (14 cases): deep `Pressure`/`Activation` upper-bound (`gain <= 5`) and `Reflection`/`Resonance`/`Clock`/`DigitSum` lower-bound (`gain >= R`) derivation chains, 8 deep necessity countermodels, and 2 December 11 corpus coverage proofs/countermodels (including the uncovered `ATG` root and `MumfordTate` specification gap).
   - Reproduce (Python, Rust `h1-rs`, and Lean 4.36.0 `Horn.lean`):
     ```sh
     python3 -B frontier_audit/h1_erh/verify_frontier_h1.py
     ```

2. **`zero_axiom_lean/` (24 bare-`prelude` zero-Mathlib, zero-axiom Lean 4.34.1 theorems)**
   - `RiemannComparisonCore.lean` (10 theorems): constructive `Eventually`/`Frequently` comparison contradiction, rational reflection pinch, open-strip localization, $K=\mathbb{Q}$ specialization, Stepanov height bound, digit-split rank preservation, and finite cap-$5$ vs $k+6$ model.
   - `DeepERHBlueprint.lean` (6 theorems): Bose half-line fee $3(p/d)$ damping bound, three-part `Activation` cap $\le 5$, Galois view-invariance, fan-splitting threshold composition, `DigitSum` depth-telescoping induction, and upper-vs-telescoping contradiction.
   - `Dec11ConjecturesCore.lean` (8 theorems): zero-Mathlib core structural reductions for `ABC` finite-box & quality exceedance, `Schanuel` differential rank & $e,\pi$ algebraic independence, `Vojta` truncated height bound, `Zilber-Pink` optimal degree sum, `Leopoldt`/`Gross-Kuz'min` rank conservation, and `ATG` root-withdrawal propagation.
   - Reproduce (verifies zero imports, zero Mathlib, and all 24 theorems report **zero axioms** under Lean 4.34.1):
     ```sh
     python3 -B frontier_audit/zero_axiom_lean/verify_zero_axiom.py
     ```

3. **`dec11_manifest/` (12-preprint December 11, 2026 Comparator manifest audit)**
   - `dec11_2026_manifest.json`: pinned snapshot of all 12 December 11 preprints, 15,848 Lean module counts, 27 Comparator configurations, 63 target theorems, and the 19-edge preprint dependency DAG.
   - Reproduce (pure Python stdlib, safe under `-O` with symlink/FIFO refusal):
     ```sh
     python3 -B -O frontier_audit/dec11_manifest/audit_dec11_manifest.py
     ```

## License

Covered under [ClassicMate Noncommercial License 1.0](../LICENSE). Free for personal study and noncommercial research; commercial use requires a written license from ClassicMate ([https://classicmate.app](https://classicmate.app)).
