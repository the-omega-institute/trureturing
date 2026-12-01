/- GID: D5/S3/Quantum/Recovery/Complementary/PetzAffineRiskTransport
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Complementary/PetzAffineRiskTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus]
   utility: none
   digest: Optimal squared-risk transport for affine tilts and its integrated lower bound. -/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Affine tilts transport optimal squared risk and its left moment. -/

noncomputable section

namespace D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport

/-- The target after tilting a weight by `1 + t * x`. -/
def tiltedScore (t x : ℝ) : ℝ := x / (1 + t * x)

private theorem tilted_score_sub {t x y : ℝ}
    (hx : 1 + t * x ≠ 0) (hy : 1 + t * y ≠ 0) :
    tiltedScore t y - tiltedScore t x = (y - x) / ((1 + t * y) * (1 + t * x)) := by
  unfold tiltedScore
  rw [div_sub_div y x hy hx]
  congr 1
  ring

private theorem tilted_score_le {t x y : ℝ} (hxy : x ≤ y)
    (hx : 0 < 1 + t * x) (hy : 0 < 1 + t * y) :
    tiltedScore t x ≤ tiltedScore t y := by
  apply sub_nonneg.mp
  rw [tilted_score_sub hx.ne' hy.ne']
  exact div_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hy.le hx.le)

/-- The actual reweighted loss for a target and prediction transformed by the same tilt. -/
private theorem affine_squared_cost_eq {t x y : ℝ}
    (hx : 1 + t * x ≠ 0) (hy : 1 + t * y ≠ 0) :
    (1 + t * x) * (tiltedScore t y - tiltedScore t x) ^ 2 =
      (y - x) ^ 2 / ((1 + t * y) ^ 2 * (1 + t * x)) := by
  rw [tilted_score_sub hx hy]
  field_simp [hx, hy] <;> ring

private theorem affine_squared_cost_ge {t x y upper : ℝ} (ht : 0 ≤ t)
    (hx : 0 < 1 + t * x) (hy : 0 < 1 + t * y) (hxu : x ≤ upper) (hyu : y ≤ upper) :
    (y - x) ^ 2 / (1 + t * upper) ^ 3 ≤
      (1 + t * x) * (tiltedScore t y - tiltedScore t x) ^ 2 := by
  have hxU := add_le_add_right (mul_le_mul_of_nonneg_left hxu ht) (1 : ℝ)
  have hyU := add_le_add_right (mul_le_mul_of_nonneg_left hyu ht) (1 : ℝ)
  have hU := hx.trans_le hxU
  rw [affine_squared_cost_eq hx.ne' hy.ne']
  apply div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (sq_pos_of_pos hy) hx)
  calc
    (1 + t * y) ^ 2 * (1 + t * x) ≤ (1 + t * upper) ^ 2 * (1 + t * x) :=
      mul_le_mul_of_nonneg_right ((sq_le_sq₀ hy.le hU.le).2 hyU) hx.le
    _ ≤ (1 + t * upper) ^ 2 * (1 + t * upper) :=
      mul_le_mul_of_nonneg_left hxU (sq_nonneg _)
    _ = _ := by ring

private theorem clipped_sq_sub_le {x lower upper : ℝ} (prediction : ℝ)
    (hlo : lower ≤ x) (hhi : x ≤ upper) :
    (x - min (max prediction lower) upper) ^ 2 ≤ (x - prediction) ^ 2 := by
  by_cases hlow : prediction < lower
  · rw [max_eq_right hlow.le, min_eq_left (hlo.trans hhi), sq_le_sq,
      abs_of_nonneg (sub_nonneg.mpr hlo),
      abs_of_nonneg (sub_nonneg.mpr (hlow.le.trans hlo))]
    linarith
  · rw [max_eq_left (le_of_not_gt hlow)]
    by_cases hhigh : upper < prediction
    · rw [min_eq_right hhigh.le, sq_le_sq, abs_of_nonpos (sub_nonpos.mpr hhi),
        abs_of_nonpos (sub_nonpos.mpr (hhi.trans hhigh.le))]
      linarith
    · simp [min_eq_left (le_of_not_gt hhigh)]

private theorem tilted_score_preimage {t lower upper r : ℝ}
    (ht : 0 ≤ t) (hlo : 0 < 1 + t * lower) (hhi : 0 < 1 + t * upper)
    (hrlo : tiltedScore t lower ≤ r) (hrhi : r ≤ tiltedScore t upper) :
    ∃ y ∈ Set.Icc lower upper, tiltedScore t y = r := by
  have htop : 1 - t * tiltedScore t upper = (1 + t * upper)⁻¹ := by
    unfold tiltedScore
    field_simp [hhi.ne'] <;> ring
  have hpos : 0 < 1 - t * r := by
    calc
      0 < (1 + t * upper)⁻¹ := inv_pos.mpr hhi
      _ = 1 - t * tiltedScore t upper := htop.symm
      _ ≤ 1 - t * r := sub_le_sub_left (mul_le_mul_of_nonneg_left hrhi ht) 1
  refine ⟨r / (1 - t * r), ⟨?_, ?_⟩, ?_⟩
  · apply (le_div_iff₀ hpos).2
    have h := (div_le_iff₀ hlo).1 hrlo
    nlinarith only [h]
  · apply (div_le_iff₀ hpos).2
    have h := (le_div_iff₀ hhi).1 hrhi
    nlinarith only [h]
  · have heq : 1 + t * (r / (1 - t * r)) = (1 - t * r)⁻¹ := by
      field_simp [hpos.ne'] <;> ring
    rw [tiltedScore, heq, div_inv_eq_mul, div_mul_cancel₀ _ hpos.ne']

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

/-- Squared prediction risk from prior masses and finite conditional outcome weights. -/
def predictionRisk (p : ι → ℝ) (kernel : ι → κ → ℝ)
    (target : ι → ℝ) (prediction : κ → ℝ) : ℝ :=
  ∑ i, ∑ o, (p i * kernel i o) * (target i - prediction o) ^ 2

private theorem prediction_risk_nonneg (p : ι → ℝ) (kernel : ι → κ → ℝ)
    (target : ι → ℝ) (prediction : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ i o, 0 ≤ kernel i o) :
    0 ≤ predictionRisk p kernel target prediction :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun o _ =>
    mul_nonneg (mul_nonneg (hp i) (hk i o)) (sq_nonneg _)

/-- Any tilted prediction admits a zero-tilt prediction for the same measurement.
The proof clips the tilted prediction and inverts the affine change of score. -/
private theorem prediction_risk_affine_transport (p x : ι → ℝ) (kernel : ι → κ → ℝ)
    (prediction : κ → ℝ) {t lower upper : ℝ} (ht : 0 ≤ t) (hlu : lower ≤ upper)
    (hlo : 0 < 1 + t * lower) (hx : ∀ i, x i ∈ Set.Icc lower upper)
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ i o, 0 ≤ kernel i o) :
    ∃ prediction₀ : κ → ℝ, predictionRisk p kernel x prediction₀ / (1 + t * upper) ^ 3 ≤
      predictionRisk (fun i => p i * (1 + t * x i)) kernel
        (fun i => tiltedScore t (x i)) prediction := by
  classical
  have hden (y : ℝ) (hy : lower ≤ y) : 0 < 1 + t * y :=
    hlo.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hy ht) 1)
  have hUpper := hden upper hlu
  let lo := tiltedScore t lower
  let hi := tiltedScore t upper
  have hlohi : lo ≤ hi := tilted_score_le hlu hlo hUpper
  have htarget (i : ι) : tiltedScore t (x i) ∈ Set.Icc lo hi :=
    ⟨tilted_score_le (hx i).1 hlo (hden (x i) (hx i).1),
      tilted_score_le (hx i).2 (hden (x i) (hx i).1) hUpper⟩
  let clipped (o : κ) := min (max (prediction o) lo) hi
  have hpreimage (o : κ) : ∃ y ∈ Set.Icc lower upper, tiltedScore t y = clipped o :=
    tilted_score_preimage ht hlo hUpper
      (le_min (le_max_right _ _) hlohi) (min_le_right _ _)
  choose prediction₀ hpred hscore using hpreimage
  refine ⟨prediction₀, ?_⟩
  simp only [predictionRisk, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro o _
  have hcost := affine_squared_cost_ge ht (hden (x i) (hx i).1)
    (hden (prediction₀ o) (hpred o).1) (hx i).2 (hpred o).2
  calc
    _ = (p i * kernel i o) * ((prediction₀ o - x i) ^ 2 / (1 + t * upper) ^ 3) := by ring
    _ ≤ (p i * kernel i o) * ((1 + t * x i) *
        (tiltedScore t (prediction₀ o) - tiltedScore t (x i)) ^ 2) :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg (hp i) (hk i o))
    _ = (p i * (1 + t * x i) * kernel i o) * (tiltedScore t (x i) - clipped o) ^ 2 := by
      rw [hscore o]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (clipped_sq_sub_le (prediction o) (htarget i).1 (htarget i).2)
      (mul_nonneg (mul_nonneg (hp i) (hden (x i) (hx i).1).le) (hk i o))

variable {μ : Type*} {Outcome : μ → Type*} [∀ m, Fintype (Outcome m)]

/-- The optimal risk over a family of measurements, with finite outcome types
that may depend on the measurement. Predictions are arbitrary real functions. -/
def bayesRisk (p x : ι → ℝ) (kernel : (m : μ) → ι → Outcome m → ℝ) : ℝ :=
  sInf (Set.range fun strategy : (Σ m, Outcome m → ℝ) =>
    predictionRisk p (kernel strategy.1) x strategy.2)

private theorem bayes_risk_le_prediction_risk (p x : ι → ℝ)
    (kernel : (m : μ) → ι → Outcome m → ℝ) (m : μ) (prediction : Outcome m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ m i o, 0 ≤ kernel m i o) :
    bayesRisk p x kernel ≤ predictionRisk p (kernel m) x prediction := by
  unfold bayesRisk
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨⟨m', prediction'⟩, rfl⟩
    exact prediction_risk_nonneg p (kernel m') x prediction' hp (hk m')
  · exact ⟨⟨m, prediction⟩, rfl⟩

/-- The same measurement family at both tilts gives the cubic risk comparison. -/
theorem bayes_risk_affine_transport [Nonempty μ] (p x : ι → ℝ)
    (kernel : (m : μ) → ι → Outcome m → ℝ)
    {t lower upper : ℝ} (ht : 0 ≤ t) (hlu : lower ≤ upper)
    (hlo : 0 < 1 + t * lower) (hx : ∀ i, x i ∈ Set.Icc lower upper)
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ m i o, 0 ≤ kernel m i o) :
    bayesRisk p x kernel / (1 + t * upper) ^ 3 ≤
      bayesRisk (fun i => p i * (1 + t * x i)) (fun i => tiltedScore t (x i)) kernel := by
  have hUpper : 0 < 1 + t * upper :=
    hlo.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hlu ht) 1)
  change bayesRisk p x kernel / (1 + t * upper) ^ 3 ≤ sInf (Set.range
    fun strategy : (Σ m, Outcome m → ℝ) =>
      predictionRisk (fun i => p i * (1 + t * x i)) (kernel strategy.1)
        (fun i => tiltedScore t (x i)) strategy.2)
  apply le_csInf
  · obtain ⟨m⟩ := ‹Nonempty μ›
    exact ⟨_, ⟨⟨m, fun _ => 0⟩, rfl⟩⟩
  · rintro _ ⟨⟨m, prediction⟩, rfl⟩
    obtain ⟨prediction₀, htransport⟩ :=
      prediction_risk_affine_transport p x (kernel m) prediction ht hlu hlo hx hp (hk m)
    exact (div_le_div_of_nonneg_right
      (bayes_risk_le_prediction_risk p x kernel m prediction₀ hp hk)
      (pow_nonneg hUpper.le 3)).trans htransport

/-- The integral of the cubic transport factor with the entropy remainder weight. -/
private theorem affine_transport_integral {upper : ℝ} (hu : -1 < upper) :
    (∫ t : ℝ in (0 : ℝ)..1, t / (1 + t * upper) ^ 3) = 1 / (2 * (1 + upper) ^ 2) := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + t * upper := by
    by_cases h : 0 ≤ upper
    · linarith only [mul_nonneg ht.1 h]
    · have hle : upper ≤ t * upper := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right ht.2 (le_of_not_ge h)
      linarith only [hu, hle]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => (s / (1 + s * upper)) ^ 2 / 2) (t / (1 + t * upper) ^ 3) t := by
    intro t ht
    have hp := hpos t (by simpa only [Set.uIcc_of_le h01] using ht)
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have ha : HasDerivAt (fun s : ℝ => 1 + s * upper) upper t := by
      simpa only [one_mul] using ((hid.mul_const upper).const_add 1)
    have h := ((hid.fun_div ha hp.ne').fun_pow 2).div_const 2
    apply h.congr_deriv
    norm_num only [one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hp.ne'] <;> ring
  have hc : ContinuousOn (fun t : ℝ => t / (1 + t * upper) ^ 3) (Set.Icc 0 1) := by
    apply continuousOn_id.div
    · exact ((continuousOn_const.add (continuousOn_id.mul continuousOn_const))).pow 3
    · intro t ht
      exact pow_ne_zero _ (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable_of_Icc h01)]
  have h1 : 1 + upper ≠ 0 := by linarith
  simp only [one_mul, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  field_simp [h1] <;> ring

/-- Integrate the optimal-risk comparison with the left-endpoint Bregman
remainder weight. Interval integrability of the tilted risk is an explicit premise. -/
theorem bayes_risk_affine_left_moment [Nonempty μ] (p x : ι → ℝ)
    (kernel : (m : μ) → ι → Outcome m → ℝ)
    {lower upper : ℝ} (hlower : -1 < lower) (hlu : lower ≤ upper)
    (hx : ∀ i, x i ∈ Set.Icc lower upper)
    (hp : ∀ i, 0 ≤ p i) (hk : ∀ m i o, 0 ≤ kernel m i o)
    (hR : IntervalIntegrable (fun t : ℝ => t *
      bayesRisk (fun i => p i * (1 + t * x i)) (fun i => tiltedScore t (x i)) kernel)
      MeasureTheory.volume 0 1) :
    bayesRisk p x kernel / (2 * (1 + upper) ^ 2) ≤
        ∫ t : ℝ in (0 : ℝ)..1, t *
          bayesRisk (fun i => p i * (1 + t * x i)) (fun i => tiltedScore t (x i)) kernel := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hpos {a : ℝ} (ha : -1 < a) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 < 1 + t * a := by
    by_cases hs : 0 ≤ a
    · linarith only [mul_nonneg ht.1 hs]
    · have hle : a ≤ t * a := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right ht.2 (le_of_not_ge hs)
      linarith only [ha, hle]
  have hu := hlower.trans_le hlu
  have hc : ContinuousOn (fun t : ℝ => t / (1 + t * upper) ^ 3) (Set.Icc 0 1) := by
    apply continuousOn_id.div
    · exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 3
    · intro t ht
      exact pow_ne_zero _ (hpos hu ht).ne'
  have hfactor := hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h01
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1, bayesRisk p x kernel * (t / (1 + t * upper) ^ 3) := by
      rw [intervalIntegral.integral_const_mul, affine_transport_integral hu, mul_one_div]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on h01 (hfactor.const_mul _) hR
      intro t ht
      calc
        _ = t * (bayesRisk p x kernel / (1 + t * upper) ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (bayes_risk_affine_transport p x kernel ht.1 hlu (hpos hlower ht) hx hp hk) ht.1

end D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport
