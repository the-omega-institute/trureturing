/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields
   mirror-E: none(waiver:literal-signed-diamond-sampler)
   anchors: []
   utility: none
   digest: Exhausting all but two cap coordinates creates exact positive conditional association robust to arbitrary positive activities. -/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact conditional two-site response of the deficit-ten diamond transfer table. -/

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapExternalFields

def zeroWeight (m : ℚ) : ℚ := m * (m - 1) * (128 * m - 158)
def oneWeight (m : ℚ) : ℚ := 252 * (m - 1)
def twoWeight : ℚ := 324

/-- With the other cap sites forbidden, count two deficit-five through
choices or three/three/four through choices in the zero-cap cell. The one-cap
cell has a chosen cap and a through-five tile anywhere else. -/
theorem refined_table_counts (m : ℚ) :
    14 ^ 2 * (m * (m - 1) / 2) +
      3 * 16 ^ 2 * (m * (m - 1) * (m - 2) / 6) = zeroWeight m ∧
    18 * 14 * (m - 1) = oneWeight m ∧ 18 ^ 2 = twoWeight := by
  unfold zeroWeight oneWeight twoWeight
  exact ⟨by ring, by ring, by norm_num⟩

theorem count_table_determinant (m : ℚ) :
    zeroWeight m * twoWeight - oneWeight m ^ 2 =
      324 * (m - 1) * (m - 2) * (128 * m - 98) := by
  unfold zeroWeight twoWeight oneWeight
  ring

theorem field_tilt_preserves_attraction (m x y : ℚ)
    (hm : 3 ≤ m) (hx : 0 < x) (hy : 0 < y) :
    0 < zeroWeight m * (x * y * twoWeight) -
      (x * oneWeight m) * (y * oneWeight m) := by
  have h₁ : 0 < m - 1 := by linarith
  have h₂ : 0 < m - 2 := by linarith
  have h₃ : 0 < 128 * m - 98 := by linarith
  have h₄ : 0 < (324 : ℚ) := by norm_num
  calc
    0 < x * y * (324 * (m - 1) * (m - 2) * (128 * m - 98)) :=
      mul_pos (mul_pos hx hy) (mul_pos (mul_pos (mul_pos h₄ h₁) h₂) h₃)
    _ = x * y * (zeroWeight m * twoWeight - oneWeight m ^ 2) := by
      rw [count_table_determinant]
    _ = zeroWeight m * (x * y * twoWeight) -
       (x * oneWeight m) * (y * oneWeight m) := by ring

/-- Increase in the conditional probability of the second cap when the first
is present rather than absent, at arbitrary strictly positive cap activities. -/
theorem field_tilt_strict_response (m x y : ℚ)
    (hm : 3 ≤ m) (hx : 0 < x) (hy : 0 < y) :
    y * oneWeight m / (zeroWeight m + y * oneWeight m) <
      (x * y * twoWeight) / (x * oneWeight m + x * y * twoWeight) := by
  have hm₀ : 0 < m := by linarith
  have h₁ : 0 < m - 1 := by linarith
  have h₂ : 0 < 128 * m - 158 := by linarith
  have ha : 0 < zeroWeight m := by unfold zeroWeight; positivity
  have hb : 0 < oneWeight m := by unfold oneWeight; positivity
  have hc : 0 < twoWeight := by norm_num [twoWeight]
  have hd₁ : 0 < zeroWeight m + y * oneWeight m := by positivity
  have hd₂ : 0 < x * oneWeight m + x * y * twoWeight := by positivity
  apply (div_lt_div_iff₀ hd₁ hd₂).2
  have h := field_tilt_preserves_attraction m x y hm hx hy
  nlinarith only [h]

theorem no_attraction_at_two (x y : ℚ) :
    zeroWeight 2 * (x * y * twoWeight) =
      (x * oneWeight 2) * (y * oneWeight 2) := by
  unfold zeroWeight twoWeight oneWeight
  ring

#print axioms refined_table_counts
#print axioms count_table_determinant
#print axioms field_tilt_preserves_attraction
#print axioms field_tilt_strict_response
#print axioms no_attraction_at_two

end D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapExternalFields
