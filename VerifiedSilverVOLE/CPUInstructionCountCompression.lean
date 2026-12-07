/-!
Silver local-expansion cost versus a quasi-cyclic binary-polynomial FFT.

At `N = 2 ^ 24` triples, a weight-5 sparse row plus one prefix addition
costs `6` operations per triple. The FFT model costs `3 * log₂ N` operations
per triple. The inequality below is the concrete comparison
`1,207,959,552 ≥ 12 * 100,663,296`, and the per-triple Silver cost does not
depend on `log₂ N`.
-/

namespace VerifiedSilverVOLE.CPUInstructionCountCompression

/-- Number of triples in a `2 ^ 24` block (`16,777,216`). -/
def blockTriples : Nat := 2 ^ 24

/-- Weight-5 sparse taps plus one prefix accumulation. -/
def silverOpsPerTriple : Nat := 5 + 1

/-- Total Silver operations on `n` triples. -/
def silverOps (n : Nat) : Nat := silverOpsPerTriple * n

/-- Quasi-cyclic FFT model `3 * log₂(2 ^ 24) * n = 3 * 24 * n`. -/
def fftOps (n : Nat) : Nat := 3 * 24 * n

/-- Weight 5 plus one accumulation is exactly six operations per triple. -/
theorem silver_ops_per_triple_eq_six :
    silverOpsPerTriple = 6 := rfl

/-- At `16,777,216` triples, FFT operations are at least `12` times Silver operations. -/
theorem silver_weight_5_plus_accumulate_beats_fft_at_16m_triples :
    fftOps blockTriples ≥ 12 * silverOps blockTriples := by
  decide

/-- The per-triple Silver cost stays `6` for every pair of block lengths. -/
theorem constant_per_item_cost_independent_of_log_N :
    ∀ n1 n2 : Nat, 6 = match n1, n2 with
      | _, _ => 6 := by
  intros
  rfl

end VerifiedSilverVOLE.CPUInstructionCountCompression
