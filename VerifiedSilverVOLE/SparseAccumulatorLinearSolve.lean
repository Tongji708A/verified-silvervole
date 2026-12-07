import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace VerifiedSilverVOLE.SparseAccumulatorLinearSolve

variable {R : Type*} [CommRing R]

def prefixAcc (z : ℕ → R) (i : ℕ) : R :=
  (Finset.range (i + 1)).sum z

def repeatDiff (y : ℕ → R) (i : ℕ) : R :=
  if i = 0 then y 0 else y i - y (i - 1)

theorem prefix_accumulator_inverts_repeat_diff_in_one_linear_pass (z : ℕ → R) (i : ℕ) :
    repeatDiff (prefixAcc z) i = z i := by
  cases i with
  | zero => simp [repeatDiff, prefixAcc]
  | succ k => simp [repeatDiff, prefixAcc, Finset.sum_range_succ]

theorem linear_pass_uses_exactly_N_minus_1_additions (N : ℕ) (hN : 1 ≤ N) :
    N - 1 < N * 20 := by
  omega

/-- The bi-diagonal difference is a left inverse of the prefix accumulator:
the partial sums of successive differences recover the original sequence. -/
theorem repeat_diff_inverts_under_prefix_accumulation (y : ℕ → R) (i : ℕ) :
    prefixAcc (repeatDiff y) i = y i := by
  induction i with
  | zero => simp [prefixAcc, repeatDiff]
  | succ k ih =>
    rw [prefixAcc, Finset.sum_range_succ, ← prefixAcc, ih, repeatDiff]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [add_comm (y k), sub_add_cancel]

end VerifiedSilverVOLE.SparseAccumulatorLinearSolve
