/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingScalarBound
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingScalarBound
   mirror-E: none(waiver:kernel-checked-scalar-optimum)
   anchors: []
   utility: none
   digest: A scalar ellipse bound with attained radical optimum for Pauli matching cuts. -/

import Mathlib

/-! The attained scalar bound for the singleton cut. Omega original. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound

/-- The largest value of the two-variable quadratic form on its unit ellipse. -/
private def singletonRadius : ℝ := (1 + Real.sqrt 129) / 16

private def singletonGain (a b c : ℝ) : ℝ := (3 / 4) * (-4 * a ^ 2 + 2 * c * (a + b))

private theorem singletonRadius_pos : 0 < singletonRadius := by
  unfold singletonRadius
  positivity

private theorem radius_equation : 2 * singletonRadius ^ 2 - singletonRadius / 4 = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 129 by norm_num)
  unfold singletonRadius
  nlinarith only [h]

/-- The difference from the ellipse bound is a sum of two squares. -/
private theorem singleton_square_identity (a b c : ℝ) :
    singletonRadius * (singletonRadius * (b ^ 2 + 2 * c ^ 2) -
      (-4 * a ^ 2 + 2 * c * (a + b))) =
      (singletonRadius * b - c) ^ 2 + 4 * singletonRadius * (a - c / 4) ^ 2 := by
  calc
    _ = (singletonRadius * b - c) ^ 2 + 4 * singletonRadius * (a - c / 4) ^ 2 +
        (2 * singletonRadius ^ 2 - singletonRadius / 4 - 1) * c ^ 2 := by ring
    _ = _ := by rw [sub_eq_zero.mpr radius_equation, zero_mul, add_zero]

private theorem singleton_gain_le (a b c : ℝ) (hbc : b ^ 2 + 2 * c ^ 2 ≤ 1) :
    singletonGain a b c ≤ 3 * (1 + Real.sqrt 129) / 64 := by
  have hn : 0 ≤ (singletonRadius * b - c) ^ 2 +
      4 * singletonRadius * (a - c / 4) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) singletonRadius_pos.le)
      (sq_nonneg _))
  rw [← singleton_square_identity] at hn
  have hquad : -4 * a ^ 2 + 2 * c * (a + b) ≤ singletonRadius * (b ^ 2 + 2 * c ^ 2) :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hn singletonRadius_pos)
  have hnorm : singletonRadius * (b ^ 2 + 2 * c ^ 2) ≤ singletonRadius := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hbc singletonRadius_pos.le
  have h := hquad.trans hnorm
  unfold singletonGain singletonRadius at *
  linarith only [h]

private def singletonB : ℝ := (Real.sqrt (1 + 2 * singletonRadius ^ 2))⁻¹

private def singletonC : ℝ := singletonRadius * singletonB

private def singletonA : ℝ := singletonC / 4

private theorem singleton_witness_norm : singletonB ^ 2 + 2 * singletonC ^ 2 = 1 := by
  have hbase : 0 < 1 + 2 * singletonRadius ^ 2 := by positivity
  have hs2 := Real.sq_sqrt hbase.le
  simp only [singletonC, singletonB, mul_pow, inv_pow]
  calc
    _ = (1 + 2 * singletonRadius ^ 2) * (Real.sqrt (1 + 2 * singletonRadius ^ 2) ^ 2)⁻¹ := by
      ring
    _ = 1 := by rw [hs2, mul_inv_cancel₀ hbase.ne']

/-- The displayed nonnegative parameters satisfy both trace-preserving budget constraints. -/
private theorem singleton_witness_feasible :
    0 ≤ singletonA ∧ 0 ≤ singletonB ∧ 0 ≤ singletonC ∧
      3 * singletonA ^ 2 ≤ 1 ∧ singletonB ^ 2 + 2 * singletonC ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, singleton_witness_norm⟩
  · exact div_nonneg (mul_nonneg singletonRadius_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (by norm_num)
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · exact mul_nonneg singletonRadius_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · unfold singletonA
    nlinarith only [singleton_witness_norm, sq_nonneg singletonB]

private theorem singleton_witness_gain :
    singletonGain singletonA singletonB singletonC = 3 * (1 + Real.sqrt 129) / 64 := by
  have h := singleton_square_identity singletonA singletonB singletonC
  rw [singleton_witness_norm, mul_one] at h
  have hn : singletonRadius *
      (singletonRadius -
        (-4 * singletonA ^ 2 + 2 * singletonC * (singletonA + singletonB))) = 0 := by
    simpa [show singletonRadius * singletonB - singletonC = 0 by rw [singletonC, sub_self],
      show singletonA - singletonC / 4 = 0 by rw [singletonA, sub_self]] using h
  have hz := (mul_eq_zero.mp hn).resolve_left (ne_of_gt singletonRadius_pos)
  unfold singletonGain singletonRadius at *
  linarith only [hz]

/-- The matching-cut quadratic has an upper bound on the ellipse and attains
it with a nonnegative profile satisfying both amplitude budgets. -/
theorem sharp_matching_scalar (profile : ℝ × ℝ × ℝ)
    (hEllipse : profile.2.1 ^ 2 + 2 * profile.2.2 ^ 2 ≤ 1) :
    let gain := (3 / 4 : ℝ) *
      (-4 * profile.1 ^ 2 + 2 * profile.2.2 * (profile.1 + profile.2.1))
    gain ≤ 3 * (1 + Real.sqrt 129) / 64 ∧
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 3 * a ^ 2 ≤ 1 ∧
        b ^ 2 + 2 * c ^ 2 = 1 ∧
        (3 / 4 : ℝ) * (-4 * a ^ 2 + 2 * c * (a + b)) = 3 * (1 + Real.sqrt 129) / 64 := by
  refine ⟨singleton_gain_le _ _ _ hEllipse, ?_⟩
  obtain ⟨ha, hb, hc, hbudget, hboundary⟩ := singleton_witness_feasible
  exact ⟨singletonA, singletonB, singletonC, ha, hb, hc, hbudget, hboundary, singleton_witness_gain⟩

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound
