/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: Control the second resolvent remainder at a moving evaluation depth. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale
import Mathlib.Analysis.Calculus.Taylor

/-! Centering the Taylor subtraction at the actual evaluation depth gives a
single integrable bound for the second remainder. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection

private def inversePower (a : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ((a + s)⁻¹)^m

private def smoothFactor (m : ℕ) (a s : ℝ) : ℝ :=
  inversePower 1 2 s * inversePower a m s

private def firstFactor (m : ℕ) (a s : ℝ) : ℝ :=
  2 * inversePower 1 3 s * inversePower a m s +
    (m : ℝ) * inversePower 1 2 s * inversePower a (m+1) s

private def secondFactor (m : ℕ) (a s : ℝ) : ℝ :=
  6 * inversePower 1 4 s * inversePower a m s +
    4 * (m : ℝ) * inversePower 1 3 s * inversePower a (m+1) s +
    (m : ℝ) * (m+1) * inversePower 1 2 s * inversePower a (m+2) s

private theorem inversePower_derivative (m : ℕ) {a s : ℝ} (h : 0 < a + s) :
    HasDerivAt (inversePower a m) (-(m : ℝ) * inversePower a (m+1) s) s := by
  cases m with
  | zero =>
    have hf : inversePower a 0 = fun _ => (1 : ℝ) := by
      funext v
      simp [inversePower]
    rw [hf]
    simpa using (hasDerivAt_const s (1 : ℝ))
  | succ n =>
    have hd : HasDerivAt (fun v : ℝ => a+v) 1 s := (hasDerivAt_id s).const_add a
    convert (hd.inv h.ne').pow (n+1) using 1
    · rfl
    · simp [inversePower, pow_succ, Nat.cast_succ]
      field_simp [h.ne']
      ring

private theorem smoothFactor_derivative (m : ℕ) {a s : ℝ}
    (ha : 0 < a + s) (hs : 0 < 1 + s) :
    HasDerivAt (smoothFactor m a) (-firstFactor m a s) s := by
  convert (inversePower_derivative 2 hs).mul (inversePower_derivative m ha) using 1
  · rfl
  · simp only [firstFactor, Nat.cast_ofNat]
    ring

private theorem firstFactor_derivative (m : ℕ) {a s : ℝ}
    (ha : 0 < a + s) (hs : 0 < 1 + s) :
    HasDerivAt (firstFactor m a) (-secondFactor m a s) s := by
  have hA := ((inversePower_derivative 3 hs).const_mul 2).mul
    (inversePower_derivative m ha)
  have hB := ((inversePower_derivative 2 hs).const_mul (m : ℝ)).mul
    (inversePower_derivative (m+1) ha)
  convert hA.add hB using 1
  · rfl
  · simp only [secondFactor, Nat.cast_ofNat, Nat.cast_succ]
    ring

private def secondDerivativeBound (m : ℕ) : ℝ :=
  (2 : ℝ)^m * (6 + 8 * (m : ℝ) + 4 * (m : ℝ) * (m+1))

private theorem inversePower_nonneg (m : ℕ) {a s : ℝ} (h : 0 ≤ a + s) :
    0 ≤ inversePower a m s :=
  pow_nonneg (inv_nonneg.mpr h) m

private theorem inversePower_le (m : ℕ) {a s b : ℝ} (hb : 0 < b) (h : b ≤ a + s) :
    inversePower a m s ≤ (b⁻¹)^m :=
  pow_le_pow_left₀ (inv_nonneg.mpr (hb.le.trans h)) (inv_anti₀ hb h) m

private theorem secondFactor_bounds (m : ℕ) {a s : ℝ}
    (ha : (1 : ℝ) / 2 ≤ a) (hs : 0 ≤ s) :
    secondFactor m a s ∈ Icc 0 (secondDerivativeBound m) := by
  have ha' : (1 : ℝ) / 2 ≤ a + s := by linarith
  have h₁ : (1 : ℝ) ≤ 1 + s := by linarith
  have hpow₁ (n : ℕ) : inversePower 1 n s ≤ 1 := by
    simpa using inversePower_le n zero_lt_one h₁
  have hpow₂ (n : ℕ) : inversePower a n s ≤ (2 : ℝ)^n := by
    simpa using inversePower_le n (by norm_num : (0 : ℝ) < 1/2) ha'
  have hn₁ (n : ℕ) : 0 ≤ inversePower 1 n s :=
    inversePower_nonneg n (zero_le_one.trans h₁)
  have hn₂ (n : ℕ) : 0 ≤ inversePower a n s :=
    inversePower_nonneg n (by linarith)
  constructor
  · unfold secondFactor
    exact add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hn₁ _)) (hn₂ _))
        (mul_nonneg (mul_nonneg (by positivity) (hn₁ _)) (hn₂ _)))
      (mul_nonneg (mul_nonneg (by positivity) (hn₁ _)) (hn₂ _))
  · unfold secondFactor secondDerivativeBound
    calc
      _ ≤ 6 * 1 * (2 : ℝ)^m +
          4 * (m : ℝ) * 1 * 2^(m+1) + (m : ℝ) * (m+1) * 1 * 2^(m+2) := by
        gcongr
        all_goals first | apply hn₂ | apply hpow₁ | apply hpow₂
      _ = _ := by rw [pow_succ _ (m+1), pow_succ _ m]; ring

private def centeredRemainder (m : ℕ) (a s : ℝ) : ℝ :=
  (smoothFactor m a s - smoothFactor m a 0 + s * firstFactor m a 0) / s^2

private theorem smoothFactor_contDiffOn (m : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 2 (smoothFactor m a) (Icc 0 b) := by
  have h (c : ℝ) (n : ℕ) (hc : 0 < c) :
      ContDiffOn ℝ 2 (inversePower c n) (Icc 0 b) := by
    unfold inversePower
    have hsum : ContDiffOn ℝ 2 (fun s : ℝ => c + s) (Icc 0 b) := by fun_prop
    exact (hsum.inv (fun s hs => (add_pos_of_pos_of_nonneg hc hs.1).ne')).pow n
  exact (h 1 2 zero_lt_one).mul (h a m ha)

private theorem smoothFactor_second (m : ℕ) {a s : ℝ}
    (ha : 0 < a + s) (hs : 0 < 1 + s) :
    iteratedDeriv 2 (smoothFactor m a) s = secondFactor m a s := by
  have h₁ : ∀ᶠ u in 𝓝 s, 0 < a + u :=
    (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds ha)
  have h₂ : ∀ᶠ u in 𝓝 s, 0 < 1 + u :=
    (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds hs)
  have h : deriv (smoothFactor m a) =ᶠ[𝓝 s] fun u => -firstFactor m a u := by
    filter_upwards [h₁,h₂] with u hu₁ hu₂
    exact (smoothFactor_derivative m hu₁ hu₂).deriv
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, h.deriv_eq]
  simpa using (firstFactor_derivative m ha hs).neg.deriv

private theorem centeredRemainder_eq (m : ℕ) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∃ t ∈ Ioo 0 s, centeredRemainder m a s = secondFactor m a t / 2 := by
  have hIcc : uIcc (0 : ℝ) s = Icc 0 s := uIcc_of_le hs.le
  have hIoo : uIoo (0 : ℝ) s = Ioo 0 s := uIoo_of_le hs.le
  have hdiff : ContDiffOn ℝ (1+1) (smoothFactor m a) (uIcc (0 : ℝ) s) :=
    hIcc ▸ smoothFactor_contDiffOn m ha
  obtain ⟨t, ht, he⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hs.ne hdiff
  rw [hIoo] at ht
  refine ⟨t, ht, ?_⟩
  have hzero : derivWithin (smoothFactor m a) (Icc 0 s) 0 = -firstFactor m a 0 :=
    (smoothFactor_derivative m (by simpa using ha) (by norm_num)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hs 0 (left_mem_Icc.mpr hs.le))
  rw [hIcc, show (1 : ℕ) = 0 + 1 by decide, taylorWithinEval_succ,
    taylor_within_zero_eval, iteratedDerivWithin_one, hzero] at he
  have hsecond := smoothFactor_second m (a := a) (s := t) (by linarith [ht.1])
    (by linarith [ht.1])
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, mul_one,
    sub_zero, pow_one, smul_eq_mul] at he
  have he' : smoothFactor m a s - (smoothFactor m a 0 + s * -firstFactor m a 0) =
      iteratedDeriv 2 (smoothFactor m a) t * s^2 / 2 := by
    simpa using he
  rw [hsecond] at he'
  apply (div_eq_iff (pow_ne_zero 2 hs.ne')).2
  nlinarith only [he']

private theorem firstFactor_bound (m : ℕ) {a : ℝ} (ha : (1 : ℝ) / 2 ≤ a) :
    2 * firstFactor m a 0 ≤ secondDerivativeBound m := by
  have hpow (n : ℕ) : inversePower a n 0 ≤ (2 : ℝ)^n := by
    simpa using inversePower_le n (by norm_num : (0 : ℝ) < 1/2)
      (show (1 : ℝ) / 2 ≤ a + 0 by simpa using ha)
  have h (n : ℕ) : inversePower 1 n 0 = 1 := by simp [inversePower]
  unfold firstFactor secondDerivativeBound
  rw [h, h]
  calc
    _ ≤ 2 * (2 * 1 * (2 : ℝ)^m + (m : ℝ) * 1 * 2^(m+1)) := by
      gcongr <;> apply hpow
    _ ≤ _ := by
      rw [pow_succ]
      nlinarith [show 0 ≤ (2 : ℝ)^m * (m : ℝ) * m by positivity,
        show 0 ≤ (2 : ℝ)^m * (m : ℝ) by positivity,
        show 0 ≤ (2 : ℝ)^m by positivity]

private theorem smoothFactor_le_zeroDepth (m : ℕ) {a s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) : smoothFactor m a s ≤ smoothFactor m a 0 := by
  have h₁ : inversePower 1 2 s ≤ inversePower 1 2 0 := by
    simpa only [inversePower, add_zero] using
      inversePower_le 2 zero_lt_one (show (1 : ℝ) ≤ 1 + s by linarith)
  have h₂ : inversePower a m s ≤ inversePower a m 0 := by
    simpa only [inversePower, add_zero] using
      inversePower_le m ha (show a ≤ a + s by linarith)
  exact mul_le_mul h₁ h₂ (inversePower_nonneg m (by linarith))
    (inversePower_nonneg 2 (by norm_num))

private theorem centeredRemainder_bound (m : ℕ) {a s : ℝ}
    (ha : (1 : ℝ) / 2 ≤ a) (hs : 0 < s) :
    centeredRemainder m a s ∈ Icc 0 (secondDerivativeBound m / (1 + s)) := by
  have ha₀ : 0 < a := lt_of_lt_of_le (by norm_num) ha
  obtain ⟨t, ht, he⟩ := centeredRemainder_eq m ha₀ hs
  have hb := secondFactor_bounds m ha ht.1.le
  have hB : 0 ≤ secondDerivativeBound m := hb.1.trans hb.2
  constructor
  · rw [he]
    positivity [hb.1]
  · by_cases hsmall : s ≤ 1
    · rw [he]
      exact (div_le_div_of_nonneg_right hb.2 (by norm_num)).trans
        (div_le_div_of_nonneg_left hB (by positivity) (by linarith))
    · have hbig : 1 ≤ s := le_of_lt (lt_of_not_ge hsmall)
      calc
        _ ≤ (s * firstFactor m a 0) / s^2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg s)
          linarith [smoothFactor_le_zeroDepth m ha₀ hs.le]
        _ = firstFactor m a 0 / s := by field_simp [hs.ne']
        _ ≤ (secondDerivativeBound m / 2) / s := by
          apply div_le_div_of_nonneg_right _ hs.le
          linarith [firstFactor_bound m ha]
        _ = secondDerivativeBound m / (2*s) := by rw [div_div]
        _ ≤ _ := div_le_div_of_nonneg_left hB (by positivity) (by linarith)

end D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection
