/- GID: D5/S3/Quantum/AURICOmega/FiniteOrderContrastRealization
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteOrderContrastRealization
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Realize every admissible rational coefficient by scalar endomorphisms of sixth power one. -/

import D5.S3.Quantum.AURICOmega.FiniteOrderContrast

/-! The positive scalar witnesses use a primitive sixth root of unity.
Changing the sign of the second endomorphism supplies all three negative coefficients. -/

namespace D5.S3.Quantum.AURICOmega.FiniteOrderContrastRealization

open Module FiniteOrderContrast

/-- Two sixth-power operators on a complex vector space realize the reflection coefficient. -/
def SixthPowerRealizable (E : Type*) [AddCommGroup E] [Module ℂ E] (d : ℚ) : Prop :=
  ∃ U V : End ℂ E, U ^ 6 = 1 ∧ V ^ 6 = 1 ∧ U ≠ 1 ∧
    ∀ x, V (U x) - (d : ℂ) • U x = V x - (d : ℂ) • V (V x)

section

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

private theorem from_scalars [Nontrivial E] {u v : ℂ} {d : ℚ}
    (hu : u ^ 6 = 1) (hv : v ^ 6 = 1) (hne : u ≠ 1)
    (h : (v - (d : ℂ)) * u = v - (d : ℂ) * v ^ 2) : SixthPowerRealizable E d := by
  let ρ := algebraMap ℂ (End ℂ E)
  refine ⟨ρ u, ρ v, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, hu, map_one]
  · rw [← map_pow, hv, map_one]
  · exact fun he ↦ hne (ρ.injective (he.trans (map_one ρ).symm))
  · intro x
    simp only [ρ, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, End.one_apply,
      smul_smul, ← sub_smul]
    apply congrArg (fun a : ℂ ↦ a • x)
    linear_combination h

private theorem negate_second {d : ℚ} (h : SixthPowerRealizable E d) :
    SixthPowerRealizable E (-d) := by
  obtain ⟨U, V, hu, hv, hne, h⟩ := h
  have hv' : (-V) ^ 6 = 1 := by
    rw [show 6 = 2 * 3 by decide, pow_mul, neg_sq, ← pow_mul]
    change V ^ 6 = 1
    exact hv
  refine ⟨U, -V, hu, hv', hne, ?_⟩
  intro x
  simpa [LinearMap.neg_apply, sub_eq_add_neg, add_comm] using congrArg Neg.neg (h x)

private theorem positive_scalar_witnesses [Nontrivial E] :
    SixthPowerRealizable E (1 / 2) ∧ SixthPowerRealizable E 1 ∧ SixthPowerRealizable E 2 := by
  let z : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz1 : z ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [z] at hre
  have hz2 : z ^ 2 = z - 1 := by
    apply Complex.ext <;>
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, z] <;> nlinarith
  have hz3 : z ^ 3 = -1 := by
    rw [show 3 = 2 + 1 by decide, pow_succ, hz2]
    linear_combination hz2
  have hz6 : z ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, hz3]
    norm_num
  have hzinv : (1 - z) * z = 1 := by linear_combination -hz2
  have hz5 : 1 - z = z⁻¹ := (eq_inv_of_mul_eq_one_left hzinv)
  have hz6inv : (1 - z) ^ 6 = 1 := by rw [hz5, inv_pow, hz6, inv_one]
  refine ⟨?_, ?_, ?_⟩
  · apply from_scalars hz6 hz6inv hz1
    push_cast
    linear_combination -(1 / 2 : ℂ) * hz2
  · apply from_scalars (u := -1) (v := 1) <;> norm_num
  · have hminus : (-1 : ℂ) ^ 6 = 1 := by norm_num
    have hne : (-1 : ℂ) ≠ 1 := by norm_num
    have hrel : (z - (2 : ℂ)) * (-1) = z - 2 * z ^ 2 := by
      linear_combination 2 * hz2
    exact from_scalars (d := 2) hminus hz6 hne (by exact_mod_cast hrel)

/-- Exactly six signed rational coefficients occur on each nontrivial complex vector space,
already with both sixth powers equal to the identity. The zero space has no such pair. -/
theorem sixth_power_realizable_iff (d : ℚ) :
    SixthPowerRealizable E d ↔ Nontrivial E ∧ (|d| = 1 ∨ |d| = 1 / 2 ∨ |d| = 2) := by
  constructor
  · rintro ⟨U, V, hu, hv, hne, h⟩
    refine ⟨?_, abs_rational_coefficient_of_endomorphisms (by decide) (by decide) hu hv hne h⟩
    rcases subsingleton_or_nontrivial E with hs | hn
    · exact (hne (by ext x; exact hs.elim _ _)).elim
    · exact hn
  · rintro ⟨hE, h⟩
    let := hE
    obtain ⟨hhalf, hone, htwo⟩ := positive_scalar_witnesses (E := E)
    rcases le_or_gt 0 d with hp | hn
    · rw [abs_of_nonneg hp] at h
      rcases h with rfl | rfl | rfl
      · exact hone
      · exact hhalf
      · exact htwo
    · rw [abs_of_neg hn] at h
      rcases h with h | h | h
      · exact (neg_neg d) ▸ negate_second (h.symm ▸ hone)
      · exact (neg_neg d) ▸ negate_second (h.symm ▸ hhalf)
      · exact (neg_neg d) ▸ negate_second (h.symm ▸ htwo)

end

end D5.S3.Quantum.AURICOmega.FiniteOrderContrastRealization
