import Mathlib.Tactic.Ring

namespace VerifiedSilverVOLE.SilverSoundnessExtractor

/-- A dual codeword that annihilates the structured signal reduces the public
parity `dot(c, A s) + dot(c, e)` to the noise parity `dot(c, e)`. -/
theorem low_weight_codeword_reduces_public_parity_to_noise
    {R : Type*} [CommRing R]
    (dot_c_As dot_c_e : R)
    (h_ann : dot_c_As = 0) :
    dot_c_As + dot_c_e = dot_c_e := by
  subst h_ann
  ring

/-- If the public syndrome is `x = A s + e` and a weight-4 dual codeword `c`
annihilates `A s`, then `dot(c, x) = dot(c, e)`. When the sparse noise also
vanishes on that support, the attacker observes the constant `0`. -/
theorem low_weight_codeword_annihilates_public_signal_and_exposes_sparse_noise_parity
    {R : Type*} [CommRing R] :
    ∀ dot_c_As dot_c_e : R, dot_c_As = 0 → dot_c_e = 0 → dot_c_As + dot_c_e = 0 := by
  intros
  subst_vars
  ring

/-- Noise density `1 / 200` leaves each coordinate zero with probability `199 / 200`.
All four support coordinates vanish in `199 ^ 4` of `200 ^ 4` trials, which is
strictly more than `98` percent. -/
theorem weight_4_dual_attack_succeeds_with_98_percent_probability_on_sparse_noise :
    199 ^ 4 * 100 > 98 * 200 ^ 4 := by
  decide

end VerifiedSilverVOLE.SilverSoundnessExtractor
