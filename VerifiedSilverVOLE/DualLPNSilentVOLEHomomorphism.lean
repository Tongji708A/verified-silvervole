import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace VerifiedSilverVOLE.DualLPNSilentVOLEHomomorphism

variable {R : Type*} [CommRing R]

/-- Subtraction linearity of a dual-LPN solver, evaluated at one output index. -/
theorem dual_lpn_solver_sub_pointwise
    {N n : ℕ}
    (S : (Fin N → R) → (Fin n → R))
    (h_sub : ∀ a b, S (fun j => a j - b j) = fun i => S a i - S b i)
    (a b : Fin N → R)
    (i : Fin n) :
    S (fun j => a j - b j) i = S a i - S b i :=
  congr_fun (h_sub a b) i

/-- Scalar linearity of a dual-LPN solver, evaluated at one output index. -/
theorem dual_lpn_solver_smul_pointwise
    {N n : ℕ}
    (S : (Fin N → R) → (Fin n → R))
    (h_smul : ∀ (c : R) (a : Fin N → R), S (fun j => c * a j) = fun i => c * S a i)
    (c : R)
    (a : Fin N → R)
    (i : Fin n) :
    S (fun j => c * a j) i = c * S a i :=
  congr_fun (h_smul c a) i

/-- A linear dual-LPN solver preserves the silent VOLE correlation
`V1 - V0 = delta • E` pointwise on the solver output. -/
theorem dual_lpn_solver_preserves_silent_vole_correlation
    {N n : ℕ}
    (S : (Fin N → R) → (Fin n → R))
    (h_sub : ∀ a b, S (fun j => a j - b j) = fun i => S a i - S b i)
    (h_smul : ∀ (c : R) (a : Fin N → R), S (fun j => c * a j) = fun i => c * S a i)
    (V1 V0 E : Fin N → R)
    (delta : R)
    (hcorr : ∀ j, V1 j - V0 j = delta * E j)
    (i : Fin n) :
    S V1 i - S V0 i = delta * S E i := by
  rw [← dual_lpn_solver_sub_pointwise S h_sub V1 V0 i]
  have hfun : (fun j => V1 j - V0 j) = fun j => delta * E j := by
    funext j
    exact hcorr j
  rw [hfun]
  exact dual_lpn_solver_smul_pointwise S h_smul delta E i

end VerifiedSilverVOLE.DualLPNSilentVOLEHomomorphism
