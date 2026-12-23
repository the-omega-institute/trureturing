/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridMonotone
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanOddGridMonotone
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Strictly order the finite odd Nyman grid thresholds. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic

set_option autoImplicit false

open Filter MeasureTheory Set

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridMonotone

open NymanOddGridAsymptotic
  (kernel kernel_bound integrable_kernel iteratedDeriv_inverse_root_sq term_zero_two
   threshold threshold_mem threshold_derivative_eq_zero)
open NymanOddLastDepth (derivative_strictAnti)

private theorem moment_pow_secant {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    ((k : ℝ) + 1) * z ^ k ≤ (k : ℝ) * z ^ (k + 1) + 1 := by
  have h := pow_add_mul_le_add_pow (a := z) (b := 1 - z) hz (by linarith) (k + 1)
  rw [show z + (1 - z) = 1 by ring, one_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  rw [pow_succ] at h ⊢
  nlinarith only [h]

private def weightedMoment (n : ℕ) (b u : ℝ) : ℝ := b^(n+1) * kernel n b u

private def resolventMoment (n : ℕ) (b : ℝ) : ℝ :=
  (4/Real.pi) * ∫ u in Ioi (0 : ℝ), weightedMoment n b u

private theorem resolvent_moment_secant (k : ℕ) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ((k : ℝ)+1)*resolventMoment (2*k) b ≤
      (k : ℝ)*resolventMoment (2*(k+1)) b + resolventMoment 0 b := by
  have hInt (n : ℕ) : Integrable (weightedMoment n b) (volume.restrict (Ioi 0)) :=
    (integrable_kernel n hb.2).const_mul (b^(n+1))
  have hL := (hInt (2*k)).const_mul ((k : ℝ)+1)
  have hR := (hInt (2*(k+1))).const_mul (k : ℝ)
  have hPoint : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ((k : ℝ)+1)*weightedMoment (2*k) b u ≤
      (k : ℝ)*weightedMoment (2*(k+1)) b u + weightedMoment 0 b u := by
    apply Eventually.of_forall
    intro u
    let y := b * (1+u^2-b)⁻¹
    let weight := u^2 / (1+u^2)^2
    have hDen : 0 < 1+u^2-b := by linarith [hb.2, sq_nonneg u]
    have hy : 0 ≤ y := mul_nonneg hb.1.le (inv_nonneg.2 hDen.le)
    have hw : 0 ≤ weight := by dsimp [weight]; positivity
    have hFactor (n : ℕ) : weightedMoment n b u = weight*y^(n+1) := by
      dsimp [weightedMoment, kernel, weight, y]
      rw [mul_pow]
      ring
    have hPow (j : ℕ) : (y^2)^j*y = y^(2*j+1) := by
      rw [← pow_mul, ← pow_succ]
    have hSec := mul_le_mul_of_nonneg_right (moment_pow_secant (sq_nonneg y) k) hy
    simp only [add_mul, one_mul, mul_assoc, hPow] at hSec
    have h := mul_le_mul_of_nonneg_left hSec hw
    rw [hFactor, hFactor, hFactor, zero_add, pow_one]
    simpa only [add_mul, one_mul, mul_add, mul_left_comm weight] using h
  have h := integral_mono_ae hL (hR.add (hInt 0)) hPoint
  simp only [integral_add' hR (hInt 0), integral_const_mul] at h
  have hScaled := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/Real.pi)
  unfold resolventMoment
  convert hScaled using 1 <;> ring

private theorem even_derivative_moment {n : ℕ} (hn : Even n) {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    (b^(n+2)/(n.factorial : ℝ)) *
        iteratedDeriv n PositiveMultiplicitySamples.kernel b =
      4*(n+1 : ℝ)-2*b-b*resolventMoment n b := by
  rw [PositiveMultiplicitySamples.iteratedDeriv_kernel n hb, hn.neg_one_pow, one_mul,
    term_zero_two, iteratedDeriv_inverse_root_sq n hb,
    show (-2 - (n : ℤ)) = -((n+2 : ℕ) : ℤ) by push_cast; omega, zpow_neg, zpow_natCast]
  unfold resolventMoment weightedMoment
  rw [integral_const_mul, pow_succ b (n+1)]
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hb.1.ne', hf, Real.pi_ne_zero]

private theorem successor_even_derivative_negative (k : ℕ) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hRoot : iteratedDeriv (2*k) PositiveMultiplicitySamples.kernel b = 0) :
    iteratedDeriv (2*(k+1)) PositiveMultiplicitySamples.kernel b < 0 := by
  have hB : 0 < b := hb.1
  have even_double (j : ℕ) : Even (2*j) := ⟨j, by omega⟩
  have hRootMoment := even_derivative_moment (even_double k) hb
  rw [hRoot, mul_zero] at hRootMoment
  have hFirst := even_derivative_moment (show Even (0 : ℕ) by decide) hb
  rw [iteratedDeriv_zero, PositiveMultiplicitySamples.kernel_formula ⟨hb.1, hb.2.le⟩] at hFirst
  have hFirstPos : 0 < (b^(0+2)/(Nat.factorial 0 : ℝ)) *
      ((1+Real.sqrt (1-b))^2 / b^2) := by positivity
  have hFirstMoment : b*resolventMoment 0 b < 4-2*b := by
    norm_num at hFirst
    norm_num at hFirstPos
    linarith
  have hSec := mul_le_mul_of_nonneg_left (resolvent_moment_secant k hb) hb.1.le
  by_contra! hNot
  have hUpper := even_derivative_moment (even_double (k+1)) hb
  have hUpperNonneg : 0 ≤ (b^(2*(k+1)+2)/((2*(k+1)).factorial : ℝ)) *
      iteratedDeriv (2*(k+1)) PositiveMultiplicitySamples.kernel b :=
    mul_nonneg (by positivity) hNot
  have hUpperMoment : b*resolventMoment (2*(k+1)) b ≤ 4*(↑(2*(k+1)) + 1)-2*b := by
    linarith
  have hScale := mul_le_mul_of_nonneg_left hUpperMoment (Nat.cast_nonneg k)
  push_cast at hRootMoment hScale
  nlinarith only [hRootMoment, hFirstMoment, hSec, hScale,
    congrArg (fun x : ℝ => (k : ℝ) * x) hRootMoment]


private theorem resolvent_moment_le_two {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hHalf : b ≤ 1/2) (n : ℕ) : resolventMoment n b ≤ 2 := by
  have hB : 0 < b := hb.1
  have hSub : 0 < 1-b := sub_pos.2 hb.2
  have hRatio : b*(1-b)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hSub]
    linarith
  have hPoint (u : ℝ) : weightedMoment n b u ≤ (1+u^2)⁻¹ := by
    have hGap : 0 < 1+u^2-b := by linarith [sq_nonneg u]
    have hNonneg : 0 ≤ kernel n b u := by dsimp [kernel]; positivity
    have hBound := mul_le_mul_of_nonneg_left (kernel_bound n le_rfl hb.2 u)
      (pow_nonneg hB.le (n+1))
    rw [Real.norm_of_nonneg hNonneg, ← mul_assoc, ← mul_pow] at hBound
    refine hBound.trans ?_
    apply mul_le_of_le_one_left (by positivity)
    exact pow_le_one₀ (by positivity) hRatio
  have hInt := integral_mono_ae
    ((integrable_kernel n hb.2).const_mul (b^(n+1)))
    integrable_inv_one_add_sq.integrableOn (Eventually.of_forall hPoint)
  rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero] at hInt
  have h := mul_le_mul_of_nonneg_left hInt (by positivity : 0 ≤ 4/Real.pi)
  have hTwo : (4/Real.pi)*(Real.pi/2) = 2 := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [hTwo] at h
  exact h

private theorem even_derivative_pos_at_or_below_half {n : ℕ} (hn : Even n) {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) (hHalf : b ≤ 1/2) :
    0 < iteratedDeriv n PositiveMultiplicitySamples.kernel b := by
  have hB : 0 < b := hb.1
  have hScaled : 0 < (b^(n+2)/(n.factorial : ℝ)) *
      iteratedDeriv n PositiveMultiplicitySamples.kernel b := by
    rw [even_derivative_moment hn hb]
    have hLe := mul_le_mul_of_nonneg_left (resolvent_moment_le_two hb hHalf n) hB.le
    linarith only [hLe, hHalf, Nat.cast_nonneg (α := ℝ) n]
  exact pos_of_mul_pos_right hScaled (by positivity)

/-- Each positive even order has threshold above one half, and increasing that order
by two strictly lowers the threshold. -/
theorem threshold_successor_order {n : ℕ} (hn : Even n) (hnPos : 0 < n) :
    (1 / 2 : ℝ) < threshold (n + 2) ∧ threshold (n + 2) < threshold n := by
  have hnNext : Even (n + 2) := hn.add ⟨1, rfl⟩
  have hz := threshold_derivative_eq_zero hnNext (by omega)
  refine ⟨lt_of_not_ge ?_, lt_of_not_ge ?_⟩
  · intro hHalf
    exact (ne_of_gt (even_derivative_pos_at_or_below_half hnNext (threshold_mem _) hHalf)) hz
  · intro hOrder
    obtain ⟨k, hk⟩ := hn
    have hOrderId : n = 2 * k := by omega
    have hNextId : n + 2 = 2 * (k + 1) := by omega
    have hRoot := threshold_derivative_eq_zero (show Even n from ⟨k, hk⟩) hnPos
    rw [hOrderId] at hRoot
    have hRoot' : iteratedDeriv (2 * k) PositiveMultiplicitySamples.kernel (threshold n) = 0 := by
      simpa only [hOrderId] using hRoot
    have hNeg := successor_even_derivative_negative k (threshold_mem n) hRoot'
    rw [← hNextId] at hNeg
    have hMono := (derivative_strictAnti hnNext).antitoneOn
      (threshold_mem n) (threshold_mem (n + 2)) hOrder
    rw [hz] at hMono
    exact hNeg.not_ge hMono

end D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridMonotone
