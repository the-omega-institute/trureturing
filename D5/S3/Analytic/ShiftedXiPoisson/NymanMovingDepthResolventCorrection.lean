/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: Control the second resolvent remainder at a moving evaluation depth. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale
import D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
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

def smoothFactor (m : ℕ) (a s : ℝ) : ℝ :=
  inversePower 1 2 s * inversePower a m s

def firstFactor (m : ℕ) (a s : ℝ) : ℝ :=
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

def centeredRemainder (m : ℕ) (a s : ℝ) : ℝ :=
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

private theorem centeredRemainder_measurable (m : ℕ) (a : ℝ) :
    Measurable (fun u : ℝ => centeredRemainder m a (u^2)) := by
  unfold centeredRemainder smoothFactor firstFactor inversePower
  fun_prop

private theorem centeredRemainder_continuousAt (m : ℕ) {a s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) :
    ContinuousAt (fun b => centeredRemainder m b s) a := by
  have h (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      ContinuousAt (fun b => inversePower b n t) a := by
    unfold inversePower
    exact (continuousAt_id.add continuousAt_const).inv₀
      (add_pos_of_pos_of_nonneg ha ht).ne' |>.pow n
  unfold centeredRemainder smoothFactor firstFactor
  exact (((continuousAt_const.mul (h m s hs)).sub
    (continuousAt_const.mul (h m 0 le_rfl))).add
      (continuousAt_const.mul
        ((continuousAt_const.mul (h m 0 le_rfl)).add
          (continuousAt_const.mul (h (m+1) 0 le_rfl))))).div_const _

private theorem weighted_centered_remainder_limit (m : ℕ) {a₀ : ℝ}
    (ha₀ : 1 / 2 < a₀) (a p q : ℝ → ℝ)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 a₀))
    (hp : Tendsto p (𝓝[>] 0) (𝓝 0))
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => ∫ u : ℝ in Ioi 0,
      (u^4 / ((u^2+(p e)^2)*(u^2+(q e)^2))) * centeredRemainder m (a e) (u^2))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ in Ioi 0, centeredRemainder m a₀ (u^2))) := by
  have hB : Integrable (fun u : ℝ => secondDerivativeBound m / (1+u^2)) := by
    simp_rw [div_eq_mul_inv]
    exact integrable_inv_one_add_sq.const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => secondDerivativeBound m / (1+u^2)) ?_ ?_ hB.integrableOn ?_
  · exact Eventually.of_forall fun e =>
      ((by fun_prop : Measurable (fun u : ℝ => u^4 /
        ((u^2+(p e)^2)*(u^2+(q e)^2)))).mul
        (centeredRemainder_measurable m (a e))).aestronglyMeasurable
  · filter_upwards [ha.eventually (Ioi_mem_nhds ha₀)] with e he
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu₀ : 0 < u := hu
    have hu₂ : 0 < u^2 := by positivity
    have hR := centeredRemainder_bound m he.le hu₂
    have hden : u^4 ≤ (u^2+(p e)^2)*(u^2+(q e)^2) := by
      calc
        u^4 = u^2*u^2 := by ring
        _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (sq_nonneg (p e)))
          (le_add_of_nonneg_right (sq_nonneg (q e))) hu₂.le (by positivity)
    have hK := div_le_one_of_le₀ hden (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hR.1)]
    exact (mul_le_of_le_one_left hR.1 hK).trans hR.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu₀ : 0 < u := hu
    have hu₄ : u^4 ≠ 0 := by positivity
    have hd (v : ℝ → ℝ) (hv : Tendsto v (𝓝[>] 0) (𝓝 0)) :
        Tendsto (fun e => u^2 + (v e)^2) (𝓝[>] 0) (𝓝 (u^2)) := by
      simpa using (tendsto_const_nhds (x := u^2)).add (hv.pow 2)
    have hden : Tendsto (fun e => (u^2+(p e)^2)*(u^2+(q e)^2)) (𝓝[>] 0) (𝓝 (u^4)) := by
      rw [show u^4 = u^2*u^2 by ring]
      exact (hd p hp).mul (hd q hq)
    have hK : Tendsto (fun e => u^4 / ((u^2+(p e)^2)*(u^2+(q e)^2)))
        (𝓝[>] 0) (𝓝 1) := by
      have h : Tendsto (fun e => u^4 / ((u^2+(p e)^2)*(u^2+(q e)^2)))
          (𝓝[>] 0) (𝓝 (u^4/u^4)) := tendsto_const_nhds.div hden hu₄
      rwa [div_self hu₄] at h
    have hR := (centeredRemainder_continuousAt m (by linarith [ha₀])
      (sq_nonneg u)).tendsto.comp ha
    simpa [Function.comp_def] using hK.mul hR

open NymanThreeEndpointThresholdScale (scaledIntegral scaledKernel shape_integral)
open NymanZeroDepthResolventCorrection (nodeWeight nodeWeight_second_moment)

private theorem movingDepth_integral_identity (k : ℕ) {p q x : ℝ}
    (hp : 0 < p) (hpq : p < q) (hx : x ≤ 1 / 2) :
    (p*q*(p+q) * scaledIntegral p q k (1,x) - 2 * smoothFactor (k+1) (1-x) 0 +
      2*p*q*firstFactor (k+1) (1-x) 0) / (p*q*(p+q)) =
    (4 / Real.pi) * ∫ u : ℝ in Ioi 0,
      (u^4 / ((u^2+p^2)*(u^2+q^2))) * centeredRemainder (k+1) (1-x) (u^2) := by
  let A := nodeWeight p q
  let f := smoothFactor (k+1) (1-x)
  let d := firstFactor (k+1) (1-x) 0
  let w := fun u : ℝ => u^2 * A u
  let C := fun u : ℝ =>
    (u^4 / ((u^2+p^2)*(u^2+q^2))) * centeredRemainder (k+1) (1-x) (u^2)
  have hq := hp.trans hpq
  have hmassA : (∫ u : ℝ in Ioi 0, A u) = Real.pi / (2*p*q*(p+q)) :=
    shape_integral p q hp hpq
  have hmassW : (∫ u : ℝ in Ioi 0, w u) = Real.pi / (2*(p+q)) :=
    nodeWeight_second_moment hp hpq
  have hA : IntegrableOn A (Ioi 0) := Integrable.of_integral_ne_zero
    (hmassA ▸ div_ne_zero Real.pi_ne_zero (by positivity))
  have hW : IntegrableOn w (Ioi 0) := Integrable.of_integral_ne_zero
    (hmassW ▸ div_ne_zero Real.pi_ne_zero (by positivity))
  have hC : IntegrableOn C (Ioi 0) := by
    have hB : Integrable (fun u : ℝ => secondDerivativeBound (k+1) / (1+u^2)) := by
      simp_rw [div_eq_mul_inv]
      exact integrable_inv_one_add_sq.const_mul _
    refine hB.integrableOn.mono' ?_ ?_
    · exact ((by fun_prop : Measurable (fun u : ℝ => u^4 /
        ((u^2+p^2)*(u^2+q^2)))).mul
          (centeredRemainder_measurable (k+1) (1-x))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu₀ : 0 < u := hu
      have hu₂ : 0 < u^2 := by positivity
      have hR := centeredRemainder_bound (k+1) (a := 1-x) (by linarith) hu₂
      have hden : u^4 ≤ (u^2+p^2)*(u^2+q^2) := by
        rw [show u^4 = u^2*u^2 by ring]
        exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg p))
          (le_add_of_nonneg_right (sq_nonneg q)) hu₂.le (by positivity)
      have hK := div_le_one_of_le₀ hden (by positivity)
      dsimp only [C]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hR.1)]
      exact (mul_le_of_le_one_left hR.1 hK).trans hR.2
  have h (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      scaledKernel p q k (1,x) u = f 0 * A u - d * w u + C u := by
    have hu₀ : 0 < u := hu
    have hAeq : scaledKernel p q k (1,x) u = A u * f (u^2) := by
      simp only [scaledKernel, one_mul, A, nodeWeight, f, smoothFactor, inversePower, mul_inv]
      rw [show 1 + u^2 - x = 1-x + u^2 by ring]
      ring
    have hdiv (u : ℝ) : (u^2)^2 = u^4 := by ring
    rw [hAeq]
    dsimp only [C, centeredRemainder, w, d, f]
    rw [hdiv]
    change _ = _ - _ + (u^4 * A u) *
      ((smoothFactor (k+1) (1-x) (u^2) - smoothFactor (k+1) (1-x) 0 +
        u^2 * firstFactor (k+1) (1-x) 0) / u^4)
    have hu₄ : u^4 ≠ 0 := by positivity
    field_simp [hu₄]
    ring
  have hKernel : (∫ u : ℝ in Ioi 0, scaledKernel p q k (1,x) u) =
      ∫ u : ℝ in Ioi 0, f 0 * A u - d * w u + C u :=
    setIntegral_congr_fun measurableSet_Ioi h
  have hSplit₁ : (∫ u : ℝ in Ioi 0, f 0 * A u - d * w u) =
      (∫ u : ℝ in Ioi 0, f 0 * A u) - ∫ u : ℝ in Ioi 0, d * w u :=
    integral_sub (hA.const_mul _) (hW.const_mul _)
  have hSplit₂ := integral_add ((hA.const_mul (f 0)).sub (hW.const_mul d)) hC
  simp only [Pi.sub_apply] at hSplit₂
  unfold scaledIntegral
  rw [hKernel, hSplit₂, hSplit₁, integral_const_mul, integral_const_mul, hmassA, hmassW]
  change (p*q*(p+q) * _ - 2 * f 0 + 2*p*q*d) / (p*q*(p+q)) =
    (4 / Real.pi) * ∫ u : ℝ in Ioi 0, C u
  field_simp [hp.ne', hq.ne', (add_pos hp hq).ne', Real.pi_ne_zero]
  ring

/-- The second correction centered at the actual evaluation depth. -/
theorem moving_depth_integral_limit (k : ℕ) :
    let I := fun p q x : ℝ => scaledIntegral p q k (1, x)
    ∀ {x₀ : ℝ}, x₀ < 1 / 2 → ∀ (p q x : ℝ → ℝ),
    Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
    Tendsto x (𝓝[>] 0) (𝓝 x₀) →
    Tendsto (fun e =>
      (p e*q e*(p e+q e) * I (p e) (q e) (x e) -
        2 * smoothFactor (k+1) (1-x e) 0 + 2*p e*q e*firstFactor (k+1) (1-x e) 0) /
        (p e*q e*(p e+q e))) (𝓝[>] 0)
      (𝓝 ((4 / Real.pi) * ∫ u : ℝ in Ioi 0, centeredRemainder (k+1) (1-x₀) (u^2))) := by
  dsimp only
  intro x₀ hx₀ p q x hq hpq hx
  have hp : Tendsto p (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (hpq.mono fun _ h => h.1.le) (hpq.mono fun _ h => h.2.le) hq
  have ha : Tendsto (fun e => 1-x e) (𝓝[>] 0) (𝓝 (1-x₀)) := hx.const_sub 1
  have hbound : (1 : ℝ) / 2 < 1-x₀ := by linarith
  have hlim := weighted_centered_remainder_limit (k+1) hbound (fun e => 1-x e) p q ha hp hq
  refine (hlim.const_mul (4 / Real.pi)).congr' ?_
  filter_upwards [hpq, hx.eventually (Iio_mem_nhds hx₀)] with e he hxe
  exact (movingDepth_integral_identity k he.1 he.2 (le_of_lt hxe)).symm

private theorem zeroDepth_centered_moment (k : ℕ) (p q : ℝ → ℝ)
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) :
    (4 / Real.pi) * (∫ u : ℝ in Ioi 0, centeredRemainder (k+1) 1 (u^2)) =
      2 * ∑ j ∈ Finset.range (k+3),
        ((k+3 : ℕ)-j : ℝ) * ((Nat.centralBinom j : ℝ) / 4^j) := by
  have h := moving_depth_integral_limit k (by norm_num : (0 : ℝ) < 1 / 2)
    p q (fun _ => 0) hq hpq tendsto_const_nhds
  have hG : smoothFactor (k+1) 1 0 = 1 := by simp [smoothFactor, inversePower]
  have hD : firstFactor (k+1) 1 0 = ((k+3 : ℕ) : ℝ) := by
    simp [firstFactor, inversePower, Nat.cast_add]
    ring
  simp only [sub_zero, hG, hD, mul_one] at h
  have hzero := NymanZeroDepthResolventCorrection.zero_depth_resolvent_second_correction
    k p q hq hpq
  refine tendsto_nhds_unique h (hzero.congr' ?_)
  exact Eventually.of_forall fun e => by
    dsimp only
    congr 1
    ring

open NymanThreeEndpointThresholdScale (clusterDepth scaledPole)

/-- The correction at actual derivative zeros, with the two subtractions evaluated
at the moving zero. -/
theorem moving_depth_pole_limit (k : ℕ) :
    let P := fun p q z : ℝ => scaledPole p q k (1, z)
    Odd k → ∀ (p q z : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), z e ∈ Ioo 0 (clusterDepth (q e) 1) ∧
      NymanThreeEndpointThresholdScale.derivative (p e) (q e) k 1 (z e) = 0) →
    let normalizer := fun e => p e*q e*(p e+q e)
    Tendsto (fun e =>
      (normalizer e * (P (p e) (q e) (z e) / (z e)^(k+2)) -
        2 * smoothFactor (k+1) (1-z e) 0 + 2*p e*q e*firstFactor (k+1) (1-z e) 0) /
        normalizer e) (𝓝[>] 0)
      (𝓝 (2 * ∑ j ∈ Finset.range (k+3),
        ((k+3 : ℕ)-j : ℝ) * ((Nat.centralBinom j : ℝ) / 4^j))) := by
  dsimp only
  intro hk p q z hq hpq hz
  have hp : Tendsto p (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (hpq.mono fun _ h => h.1.le) (hpq.mono fun _ h => h.2.le) hq
  have hscale := NymanVaryingEndpointThresholdScale.varying_threshold_scale k p q hq hpq hk z
    (by
      simpa only [clusterDepth, NymanThreeEndpointThresholdScale.derivative,
        NymanThreeEndpointThresholdScale.cluster, one_pow, one_mul] using hz)
  have hnorm : Tendsto (fun e => p e*q e*(p e+q e)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hp.mul hq).mul (hp.add hq)
  have hpower : Tendsto (fun e => (z e)^(k+2)) (𝓝[>] 0) (𝓝 0) := by
    have h := hscale.mul hnorm
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hpq] with e he
    have hqe := he.1.trans he.2
    have hn := (mul_pos (mul_pos he.1 hqe) (add_pos he.1 hqe)).ne'
    exact div_mul_cancel₀ _ hn
  have hz₀ : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun y hy => hz.mono fun _ hr => hy.trans hr.1.1, fun y hy => ?_⟩
    have hyPow : 0 < y^(k+2) := pow_pos hy _
    filter_upwards [hpower.eventually (Iio_mem_nhds hyPow)] with e he
    exact lt_of_not_ge fun hge => (not_le_of_gt he) (pow_le_pow_left₀ hy.le hge _)
  have hlimit := moving_depth_integral_limit k (by norm_num : (0 : ℝ) < 1/2) p q z hq hpq hz₀
  simp only [sub_zero] at hlimit
  rw [zeroDepth_centered_moment k p q hq hpq] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [hpq, hz] with e he hr
  have hbal := NymanThreeEndpointThresholdScale.scaled_balance he.1 he.2 zero_lt_one k hk hr.1
  simp only [hr.2, one_pow, one_mul, mul_zero] at hbal
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hread := sub_eq_zero.mp ((mul_eq_zero.mp hbal.symm).resolve_left hfac)
  have hzPow : (z e)^(k+2) ≠ 0 := pow_ne_zero _ hr.1.1.ne'
  have hpole : scaledPole (p e) (q e) k (1,z e) / (z e)^(k+2) =
      scaledIntegral (p e) (q e) k (1,z e) :=
    (div_eq_iff hzPow).2 (hread.trans (mul_comm _ _))
  rw [hpole]

end D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection
