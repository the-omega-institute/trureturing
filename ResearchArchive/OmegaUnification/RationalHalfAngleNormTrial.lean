module

public import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.FLT.Four

/-! The norm factor from a right-corner rational half-angle is a nonsquare. -/

namespace RationalHalfAngleNormTrial

public theorem norm_factor_nonsquare (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ¬ IsSquare ((m ^ 4 + n ^ 4 : ℤ) : ℚ) := by
  intro h
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp h
  apply not_fermat_42 (c := z) hm hn
  simpa only [pow_two] using hz

end RationalHalfAngleNormTrial
