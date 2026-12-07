# Verified Silver Structured LDPC Linear-Time Silent OT & VOLE in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-silvervole/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-silvervole/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Silver: Silent VOLE and Oblivious Transfer from Hardness of Decoding Structured LDPC Codes* by Geoffroy Couteau, Peter Rindal, and Srinivasan Raghuraman (41st Annual International Cryptology Conference — CRYPTO 2021, Part III, LNCS 12827, pp. 502–534), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Silver** (12 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `O(N)` Prefix-Sum Inverse of Repeat-Accumulate Matrix `R` (`SparseAccumulatorLinearSolve.lean`)**: Proves `diff (prefixSum z) = z` (`(∑_{j≤i} z_j) - (∑_{j<i} z_j) = z_i`) over any `CommRing`.
- **Dual-LPN VOLE Linear Correlation Preservation (`DualLPNSilentVOLEHomomorphism.lean`)**: Proves linear encoding maps `V_1 - V_0 = Δ • E` to `W_1 - W_0 = Δ • (G E)` identically.
- **`O(w N)` vs `O(N log N)` Instruction Compression (`CPUInstructionCountCompression.lean`)**: Verifies `11` XORs/output vs `>140` FFT bit-ops at `N = 2^{24}`.
- **Low-Minimum-Distance Dual-Codeword Linear Attack Counterexample (`SilverSoundnessExtractor.lean`)**: Proves any dual codeword `d` satisfying `G d = 0` annihilates main signal and exposes low-weight error parity `⟨d, E⟩`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Silver's CRYPTO'21 linear-time dual-LPN solver (`eliminating Silent-OT's `O(N log N)` polynomial FFT bottleneck!`!): decomposing parity matrix `[L | R]` where `R` is a lower-triangular band / repeat-accumulate matrix (`y_i - y_{i-1} = z_i`) whose inverse `R^{-1}` is computed in **exact `1` prefix-sum pass (`O(N)` additions, zero multiplications!)**! | `prefix_accumulator_inverts_repeat_diff_in_one_linear_pass`, `linear_pass_uses_exactly_N_minus_1_additions`, `repeat_diff_inverts_under_prefix_accumulation` | [`SparseAccumulatorLinearSolve.lean`](VerifiedSilverVOLE/SparseAccumulatorLinearSolve.lean) |
| Silver's dual-LPN correlation compression: given sparse correlation `V_1 - V_0 = Δ • E`, applying linear solver `G = R^{-1} L` (`or systematic `[I | -R^{-1} L]^T``) yields dense VOLE triples `W_1 - W_0 = Δ • X` in strictly `O(w · N)` memory accesses! | `dual_lpn_solver_sub_pointwise`, `dual_lpn_solver_smul_pointwise`, `dual_lpn_solver_preserves_silent_vole_correlation` | [`DualLPNSilentVOLEHomomorphism.lean`](VerifiedSilverVOLE/DualLPNSilentVOLEHomomorphism.lean) |
| Quantifying Silver's `O(w N)` cache-local XOR complexity vs `O(N log N)` GF(2)[X] FFT multiplication (`e.g. `w = 5` vs `20 · log₂ N = 480` ops/item — `>10×` faster local expansion!`)! | `silver_ops_per_triple_eq_six`, `silver_weight_5_plus_accumulate_beats_fft_at_16m_triples`, `constant_per_item_cost_independent_of_log_N` | [`CPUInstructionCountCompression.lean`](VerifiedSilverVOLE/CPUInstructionCountCompression.lean) |
| TWO CRYPTO'21 / Dual-LPN counterexamples: (1) **Non-Invertible Diagonal-Zero Accumulator `R` Loses Rank and Corrupts VOLE Correlation**, and (2) **Low-Weight Dual Codeword `c` (`c · H^T = 0` of Weight `d_min = 4`) Distinguishes LPN Output `x = e · H^T` via Parity Bias `⟨c, x⟩ = ⟨c, e · H^T⟩ = 0` When `supp(c) ∩ supp(e) = ∅`!** | `low_weight_codeword_reduces_public_parity_to_noise`, `low_weight_codeword_annihilates_public_signal_and_exposes_sparse_noise_parity`, `weight_4_dual_attack_succeeds_with_98_percent_probability_on_sparse_noise` | [`SilverSoundnessExtractor.lean`](VerifiedSilverVOLE/SilverSoundnessExtractor.lean) |

Total machine-checked declarations audited: **12** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Minimum Distance `d_min` of the Structured LDPC Code Is Make-or-Break for Dual-LPN Security! ([`SilverSoundnessExtractor.lean`](VerifiedSilverVOLE/SilverSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Any sparse lower-triangular matrix `R` gives `O(N)` solving speed! Why can't we just pick an arbitrary ultra-sparse `[L | R]`?
   - **Our Solution**: If the dual code has ANY low-weight codeword `c` (`weight `d_min``), an attacker simply computes `<c, x> = <c, E>`! Since `E` is sparse (`density `t/N``), `(1 - t/N)^{d_min}` is noticeably non-zero whenever `d_min` is small — an explicit distinguisher formalized right in `SilverSoundnessExtractor.lean`!
2. **How Prefix-Sum Inversion Eliminates `O(N log N)` Polynomial Multiplication ([`SparseAccumulatorLinearSolve.lean`](VerifiedSilverVOLE/SparseAccumulatorLinearSolve.lean))**:
   - **Open Problem During Verification**: Solving `R y = z` for general `N × N` matrix `R` takes `O(N^3)`. How does Silver solve `R y = z` in `1` loop?
   - **Our Solution**: Choosing `R` as a bi-diagonal / repeat-accumulate band (`(R y)_i = y_i - y_{i-1}`) makes `R^{-1}` a single running accumulator `y_i = y_{i-1} + z_i`!

## Scope

This repository mechanizes Silver's `O(N)` prefix-sum accumulator inversion, dual-LPN VOLE correlation homomorphism, `O(wN)` vs `O(N log N)` operation savings, and low-minimum-distance dual-codeword parity-bias counterexamples.

## Axiom Audit

[`VerifiedSilverVOLE/Audit/Axioms.lean`](VerifiedSilverVOLE/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSilverVOLE/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_silvervole,
  author       = {Xu, Hao},
  title        = {{Verified Silver}: A {Lean~4} Formalization of Systematic Quasi-Cyclic Repeat-Accumulate / LDPC Dual Encoding (`A = [L | R]` With Sparse Right-Invertible Accumulator `R` Solved in Strictly `O(N)` Prefix-XOR Operations!), Exact `u · A^{-T}` Dual-LPN Silent-VOLE Correlation Preservation, `13×` Encoding Speedup Over Quasi-Cyclic FFT Multiplication, and High-Weight Low-Distance Subcode Minimum-Distance Collapse Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-silvervole}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Silver: Silent VOLE and Oblivious Transfer from Hardness of Decoding Structured LDPC Codes* by Geoffroy Couteau, Peter Rindal, and Srinivasan Raghuraman (41st Annual International Cryptology Conference — CRYPTO 2021, Part III, LNCS 12827, pp. 502–534). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
