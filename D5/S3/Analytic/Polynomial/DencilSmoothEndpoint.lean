/- GID: D5/S3/Analytic/Polynomial/DencilSmoothEndpoint
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The removable angular endpoint of the Dencil smooth correlation. -/

module

public import D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import all D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The radial moment derivatives give the removable smooth error at angle zero and its bound.
-/

open Set Filter MeasureTheory intervalIntegral Complex
open scoped ComplexConjugate Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

@[expose] public noncomputable section

private def betaAngle (u : ℝ) : ℂ := exp (-(u : ℂ) * I)

private theorem betaAngle_re (u : ℝ) : (betaAngle u).re = Real.cos u := by
  rw [betaAngle, ← ofReal_neg, exp_ofReal_mul_I_re, Real.cos_neg]

private theorem betaAngle_norm (u : ℝ) : ‖betaAngle u‖ = 1 := by
  rw [betaAngle, ← ofReal_neg, norm_exp_ofReal_mul_I]

@[simp] private theorem betaAngle_zero : betaAngle 0 = 1 := by simp [betaAngle]

private theorem betaAngle_hasDerivAt (u : ℝ) :
    HasDerivAt betaAngle (betaAngle u * -I) u := by
  have h := (Complex.hasDerivAt_exp (-(u : ℂ) * I)).comp u
    (((hasDerivAt_id (u : ℂ)).comp_ofReal).neg.mul_const I)
  change HasDerivAt (fun v : ℝ => exp (-(v : ℂ) * I)) (_ * -I) u
  simpa [betaAngle, Function.comp_def] using h

private theorem radial_moment_hasDerivAt {f : ℂ → ℂ} {B : ℝ}
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B)
    {w : ℝ → ℂ} (hw : Continuous w) {r : ℂ} (hr : 0 < r.re) :
    IntervalIntegrable (fun s : ℝ => w s * ((s : ℂ) * deriv f ((s : ℂ) * r))) volume 0 1 ∧
    HasDerivAt (fun v => betaRadialMoment f v w)
      (∫ s : ℝ in 0..1, w s * ((s : ℂ) * deriv f ((s : ℂ) * r))) r := by
  let U : Set ℂ := {v | r.re / 2 < v.re}
  have hrU : r ∈ U := by
    change r.re / 2 < r.re
    linarith
  have hU : U ∈ 𝓝 r := (isOpen_lt continuous_const continuous_re).mem_nhds hrU
  let H : Set ℂ := {z | 0 < z.re}
  have hH : IsOpen H := isOpen_lt continuous_const continuous_re
  have hfOn : DifferentiableOn ℂ f H := fun z hz => (hf z hz).differentiableWithinAt
  have hD : ContinuousOn (deriv f) H :=
    ((hfOn.analyticOnNhd hH).contDiffOn (n := 1) hH.uniqueDiffOn).continuousOn_deriv_of_isOpen hH le_rfl
  let F (v : ℂ) (s : ℝ) := w s * f ((s : ℂ) * v)
  let D (v : ℂ) (s : ℝ) := w s * ((s : ℂ) * deriv f ((s : ℂ) * v))
  have hpos (v : ℂ) (hv : v ∈ U) (s : ℝ) (hs : 0 < s) :
      0 < ((s : ℂ) * v).re := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos hs (lt_trans (by positivity) hv)
  have hF (v : ℂ) (hv : v ∈ U) : ContinuousOn (F v) (Ioo 0 1) := by
    exact hw.continuousOn.mul (hfOn.continuousOn.comp
      (continuous_ofReal.mul continuous_const).continuousOn (fun s hs => hpos v hv s hs.1))
  have hD₀ : ContinuousOn (D r) (Ioo 0 1) := by
    exact hw.continuousOn.mul (continuous_ofReal.continuousOn.mul (hD.comp
      (continuous_ofReal.mul continuous_const).continuousOn
      (fun s hs => hpos r hrU s hs.1)))
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)] with s hs
    exact hs.mpr
  have hμ : volume.restrict (uIoc (0 : ℝ) 1) = volume.restrict (Ioo 0 1) := by
    rw [uIoc_of_le zero_le_one]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hFint : IntervalIntegrable (F r) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hBound := (hw.norm.mul (continuous_const (y := B))).intervalIntegrable (μ := volume) 0 1
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hBound
    apply hBound.mono' ((hF r hrU).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact norm_mul (w s) _ ▸ mul_le_mul_of_nonneg_left (hB _ (hpos r hrU s hs.1)) (norm_nonneg _)
  have hCauchy (v : ℂ) (hv : v ∈ U) (s : ℝ) (hs : 0 < s) : ‖D v s‖ ≤ ‖w s‖ * (4 * B / r.re) := by
    let z := (s : ℂ) * v
    have hradius : 0 < s * r.re / 4 := by positivity
    have hsub : Metric.closedBall z (s * r.re / 4) ⊆ H := by
      intro y hy
      have hy' : ‖y - z‖ ≤ s * r.re / 4 := by simpa [dist_eq_norm] using hy
      have hz : z.re = s * v.re := by simp [z, mul_re]
      have hh := (re_le_norm (z - y)).trans (by rw [norm_sub_rev])
      rw [sub_re, hz] at hh
      change 0 < y.re
      have hv' : r.re / 2 < v.re := hv
      nlinarith only [hy', hh, mul_lt_mul_of_pos_left hv' hs, mul_pos hs hr]
    have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hradius
      ((hfOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl)
      (fun y hy => hB y (hsub (Metric.sphere_subset_closedBall hy)))
    unfold D
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs.le]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      s * ‖deriv f z‖ ≤ s * (B / (s * r.re / 4)) := mul_le_mul_of_nonneg_left hd hs.le
      _ = 4 * B / r.re := by field_simp
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun s => ‖w s‖ * (4 * B / r.re)) hU
    (Filter.eventually_of_mem hU (fun v hv => by
      rw [hμ]
      exact (hF v hv).aestronglyMeasurable measurableSet_Ioo))
    hFint (hμ ▸ hD₀.aestronglyMeasurable measurableSet_Ioo)
    (hae.mono fun s hs hs' v hv => hCauchy v hv s (hs hs').1)
    ((hw.norm.mul continuous_const).intervalIntegrable 0 1)
    (hae.mono fun s hs hs' v hv => by
      have hZ := (hasDerivAt_id v).const_mul (s : ℂ)
      have h := (hf _ (hpos v hv s (hs hs').1)).hasDerivAt.comp v hZ
      exact (h.const_mul (w s)).congr_deriv (by simp [D, mul_comm]))

private theorem angular_moment_hasDerivAt {f : ℂ → ℂ} {B : ℝ}
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B)
    {w : ℝ → ℂ} (hw : Continuous w) :
    IntervalIntegrable (fun s : ℝ => w s * ((s : ℂ) * deriv f (s : ℂ))) volume 0 1 ∧
    HasDerivAt (fun u => betaRadialMoment f (betaAngle u) w)
      (betaRadialMoment (fun z => z * deriv f z) 1 w * -I) 0 := by
  obtain ⟨hi, hd⟩ := radial_moment_hasDerivAt hf hB hw (r := 1) (by simp)
  refine ⟨by simpa only [mul_one] using hi, ?_⟩
  have h : HasDerivAt (fun v => betaRadialMoment f v w)
      (betaRadialMoment (fun z => z * deriv f z) 1 w) (betaAngle 0) := by
    simpa only [betaAngle_zero, betaRadialMoment, mul_one] using hd
  refine (h.scomp 0 (betaAngle_hasDerivAt 0)).congr_deriv ?_
  rw [smul_eq_mul, betaAngle_zero, one_mul, mul_comm]

private theorem hasDerivAt_div_sin_limit {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (h0 : f 0 = 0) :
    Filter.Tendsto (fun u => f u / Real.sin u) (𝓝[≠] 0) (𝓝 d) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hf).div Real.tendsto_sin_div_nhdsNE_zero one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := (0 : ℝ))] with u hu
  have hne : u ≠ 0 := hu
  simp only [Pi.div_apply, slope, sub_zero, h0, vsub_eq_sub, smul_eq_mul]
  by_cases hs : Real.sin u = 0
  · simp [hs]
  · field_simp

private theorem differentiableAt_limitingBetaG (t : ℝ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (limitingBetaG t) z :=
  ((hasDerivAt_id z).const_add (1 : ℂ) |>.cpow_const
    (mem_slitPlane_iff.mpr (.inl (by simp; linarith)))).differentiableAt

private theorem differentiableAt_normalizedBetaG {t : ℝ} (ht₁ : t < 1) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (normalizedBetaG t k) z := by
  unfold normalizedBetaG
  have hden : 1 + z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl (by simp; linarith)))
  have hInv : DifferentiableAt ℂ (fun v : ℂ => (1 + v)⁻¹) z :=
    (differentiableAt_id.const_add 1).inv hden
  exact (hInv.const_mul _).mul
    ((hasDerivAt_complexBetaLeft t ht₁ k (mem_slitPlane_iff.mpr (.inl hz))).differentiableAt.div_const _)

private theorem differentiableAt_normalizedBetaError {t : ℝ} (ht₁ : t < 1) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (normalizedBetaError t k) z :=
  (differentiableAt_normalizedBetaG ht₁ k hz).sub
    ((differentiableAt_limitingBetaG t hz).const_mul _)

private theorem norm_normalizedBetaError_le_eps {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖normalizedBetaError t k z‖ ≤ (1 - t) / (k : ℝ) := by
  have hden : ‖z‖ ≤ ‖1 + z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, add_re, add_im, one_re, one_im, zero_add]
    nlinarith
  have hn : 0 < ‖1 + z‖ := norm_pos_iff.mpr
    (slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl (by simp; linarith))))
  exact (norm_normalizedBetaError_le ht ht₁ hk hz).trans
    (mul_le_of_le_one_right (by positivity) ((div_le_one hn).mpr hden))

private theorem norm_normalizedBetaG_le_one_add_eps {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖normalizedBetaG t k z‖ ≤ 1 + (1 - t) / (k : ℝ) := by
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  calc
    _ = ‖(betaD t k : ℂ) * limitingBetaG t z + normalizedBetaError t k z‖ := by
      simp only [limitingBetaG, normalizedBetaError, add_sub_cancel]
    _ ≤ ‖(betaD t k : ℂ) * limitingBetaG t z‖ + ‖normalizedBetaError t k z‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hd]
      exact add_le_add
        ((mul_le_of_le_one_right hd (norm_limitingBetaG_le_one hz ht₁)).trans hd₁)
        (norm_normalizedBetaError_le_eps ht ht₁ hk hz)

private theorem limitingBetaG_real (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ a : ℝ, limitingBetaG t (s : ℂ) = a := by
  exact ⟨(1 + s) ^ (t - 1), by rw [limitingBetaG, ofReal_cpow (by positivity), ofReal_add, ofReal_one]⟩

private theorem normalizedBetaG_real (t : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ a : ℝ, normalizedBetaG t k (s : ℂ) = a := by
  let F (y : ℝ) := y ^ k * (1 - y) ^ (-t) * (y + s) ^ t
  have h : complexBetaLeft t k (s : ℂ) = ((∫ y in (0 : ℝ)..1, F y : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, complexBetaLeft]
    apply integral_congr_Ioo_of_le zero_le_one
    intro y hy
    have hyS : 0 ≤ y + s := add_nonneg hy.1.le hs
    simp only [F, ofReal_mul, ofReal_cpow hyS, ofReal_add]
  refine ⟨betaD t k * (1 + s)⁻¹ * ((∫ y in (0 : ℝ)..1, F y) / realBetaIntegral ((k : ℝ) + 1 + t) (1 - t)), ?_⟩
  rw [normalizedBetaG, h]
  push_cast
  rfl

private theorem betaRadialMoment_real {f : ℂ → ℂ} {w : ℝ → ℝ}
    (hf : ∀ s : ℝ, 0 ≤ s → ∃ a : ℝ, f (s : ℂ) = a) :
    ∃ a : ℝ, betaRadialMoment f 1 (fun s => (w s : ℂ)) = a := by
  refine ⟨∫ s in (0 : ℝ)..1, w s * (f (s : ℂ)).re, ?_⟩
  rw [← intervalIntegral.integral_ofReal, betaRadialMoment]
  apply integral_congr_Ioo_of_le zero_le_one
  intro s hs
  obtain ⟨a, ha⟩ := hf s hs.1.le
  simp [ha]

private def angularErrorNumerator (t : ℝ) (k : ℕ) (u : ℝ) : ℂ :=
  let r := betaAngle u
  let J f := betaRadialMoment f r (fun _ => 1)
  let W f := betaRadialMoment f r (fun s => 1 - (s : ℂ))
  let T f := betaRadialMoment f r (fun s => (s : ℂ))
  let g := normalizedBetaG t k
  let L := limitingBetaG t
  let η := normalizedBetaError t k
  let d : ℂ := betaD t k
  r * T η + (t : ℂ) * (J η * conj (W g) + d * J L * conj (W η)) +
    (t : ℂ) * d * (d - 1) * (J L * conj (W L))

private theorem angularErrorNumerator_im_zero (t : ℝ) (k : ℕ) :
    (angularErrorNumerator t k 0).im = 0 := by
  have hη (s : ℝ) (hs : 0 ≤ s) : ∃ a : ℝ, normalizedBetaError t k (s : ℂ) = a := by
    obtain ⟨a, ha⟩ := normalizedBetaG_real t k hs
    obtain ⟨b, hb⟩ := limitingBetaG_real t hs
    exact ⟨a - betaD t k * b, by
      change normalizedBetaG t k (s : ℂ) - (betaD t k : ℂ) * limitingBetaG t (s : ℂ) = _
      rw [ha, hb, ofReal_sub, ofReal_mul]⟩
  have hJ {f : ℂ → ℂ} (hf : ∀ s : ℝ, 0 ≤ s → ∃ a : ℝ, f (s : ℂ) = a) :=
    betaRadialMoment_real (w := fun _ => 1) hf
  have hW (f : ℂ → ℂ) (hf : ∀ s : ℝ, 0 ≤ s → ∃ a : ℝ, f (s : ℂ) = a) :
      ∃ a : ℝ, betaRadialMoment f 1 (fun s => 1 - (s : ℂ)) = a := by
    simpa only [ofReal_sub, ofReal_one] using betaRadialMoment_real (w := fun s => 1 - s) hf
  obtain ⟨a, ha⟩ := betaRadialMoment_real (w := id) hη
  obtain ⟨b, hb⟩ := hJ hη
  obtain ⟨c, hc⟩ := hW _ (fun _ => normalizedBetaG_real t k)
  obtain ⟨d, hd⟩ := hJ (fun _ => limitingBetaG_real t)
  obtain ⟨e, he⟩ := hW _ hη
  obtain ⟨f, hf⟩ := hW _ (fun _ => limitingBetaG_real t)
  simp only [ofReal_one, id_eq] at ha hb hd
  unfold angularErrorNumerator
  dsimp only
  rw [betaAngle_zero, ha, hb, hc, hd, he, hf]
  simp only [← ofReal_one, ← ofReal_sub, conj_ofReal, ← ofReal_mul, ← ofReal_add, ofReal_im]

private theorem hasDerivAt_conj_real {f : ℝ → ℂ} {x : ℝ} {a : ℂ} (h : HasDerivAt f a x) :
    HasDerivAt (fun u => conj (f u)) (conj a) x :=
  (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h)

private theorem angularErrorNumerator_differentiableAt {t : ℝ} (ht : 0 < t)
    (ht₁ : t < 1) {k : ℕ} (hk : 0 < k) :
    DifferentiableAt ℝ (angularErrorNumerator t k) 0 := by
  have hη {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_normalizedBetaError ht₁ k h)
      (fun _ h => norm_normalizedBetaError_le_eps ht ht₁ hk h.le) hw |>.2
  have hL {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_limitingBetaG t h)
      (fun _ h => norm_limitingBetaG_le_one h.le ht₁) hw |>.2
  have hg {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_normalizedBetaG ht₁ k h)
      (fun _ h => norm_normalizedBetaG_le_one_add_eps ht ht₁ hk h.le) hw |>.2
  have hw : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have h := (((betaAngle_hasDerivAt 0).mul (hη continuous_ofReal)).add
    ((((hη (continuous_const (y := (1 : ℂ)))).mul (hasDerivAt_conj_real (hg hw))).add
      (((hL (continuous_const (y := (1 : ℂ)))).const_mul (betaD t k : ℂ)).mul
        (hasDerivAt_conj_real (hη hw)))).const_mul (t : ℂ))).add
    (((hL (continuous_const (y := (1 : ℂ)))).mul (hasDerivAt_conj_real (hL hw))).const_mul
      ((t : ℂ) * (betaD t k : ℂ) * ((betaD t k : ℂ) - 1)))
  exact h.differentiableAt

private def endpointRadialFactor (s : ℝ) : ℝ := s / (1 + s)

private theorem continuousOn_endpointRadialFactor : ContinuousOn endpointRadialFactor (Icc 0 1) :=
  continuous_id.continuousOn.div (continuous_const.add continuous_id).continuousOn
    (fun _ hs => by dsimp; linarith [hs.1])

private theorem endpointRadialFactor_integrals :
    (∫ s in (0 : ℝ)..1, endpointRadialFactor s) = 1 - Real.log 2 ∧
    (∫ s in (0 : ℝ)..1, (1 - s) * endpointRadialFactor s) = 3 / 2 - 2 * Real.log 2 ∧
    (∫ s in (0 : ℝ)..1, s * (endpointRadialFactor s + s / (1 + s)^2)) = 1 - Real.log 2 := by
  let A := fun s : ℝ => s - Real.log (1 + s)
  let B := fun s : ℝ => 2 * s - s^2 / 2 - 2 * Real.log (1 + s)
  let C := fun s : ℝ => s^2 / 2 - Real.log (1 + s) - (1 + s)⁻¹
  have hU (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : 0 < 1 + s := by
    rw [uIcc_of_le zero_le_one] at hs
    linarith [hs.1]
  have hLog (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 + s)⁻¹ s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log (hU s hs).ne').comp s ((hasDerivAt_id s).const_add 1)
  have hA (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : HasDerivAt A (endpointRadialFactor s) s :=
    ((hasDerivAt_id s).sub (hLog s hs)).congr_deriv (by
      unfold endpointRadialFactor
      field_simp [(hU s hs).ne']
      all_goals ring)
  have hB (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt B ((1 - s) * endpointRadialFactor s) s :=
    ((((hasDerivAt_id s).const_mul 2).sub (((hasDerivAt_id s).pow 2).div_const 2)).sub
      ((hLog s hs).const_mul 2)).congr_deriv (by
        unfold endpointRadialFactor
        simp only [id_eq]
        field_simp [(hU s hs).ne']
        all_goals ring)
  have hC (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt C (s * (endpointRadialFactor s + s / (1 + s)^2)) s :=
    (((((hasDerivAt_id s).pow 2).div_const 2).sub (hLog s hs)).sub
      (((hasDerivAt_id s).const_add 1).inv (hU s hs).ne')).congr_deriv (by
        unfold endpointRadialFactor
        simp only [id_eq]
        field_simp [(hU s hs).ne']
        all_goals ring)
  have hF := continuousOn_endpointRadialFactor
  have hG : ContinuousOn (fun s : ℝ => s / (1 + s)^2) (Icc 0 1) :=
    continuous_id.continuousOn.div ((continuous_const.add continuous_id).pow 2).continuousOn
      (fun _ hs => pow_ne_zero _ (by dsimp; linarith [hs.1]))
  rw [← uIcc_of_le zero_le_one] at hF hG
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_eq_sub_of_hasDerivAt hA hF.intervalIntegrable]
    norm_num [A]
  · rw [integral_eq_sub_of_hasDerivAt hB
      (((continuous_const.sub continuous_id).continuousOn.mul hF).intervalIntegrable)]
    norm_num [B]
  · rw [integral_eq_sub_of_hasDerivAt hC
      ((continuous_id.continuousOn.mul (hF.add hG)).intervalIntegrable)]
    norm_num [C]
    ring

private theorem norm_endpoint_moment_le {f : ℂ → ℂ} {w B : ℝ → ℝ}
    (hw : Continuous w) (hB : ContinuousOn B (Icc 0 1))
    (hw₀ : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ w s)
    (hf : ∀ s ∈ Ioc (0 : ℝ) 1, ‖f (s : ℂ)‖ ≤ B s) :
    ‖betaRadialMoment f 1 (fun s => (w s : ℂ))‖ ≤ ∫ s : ℝ in 0..1, w s * B s := by
  have h := (hw.continuousOn.mul hB)
  rw [← uIcc_of_le zero_le_one] at h
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ h.intervalIntegrable
  exact Eventually.of_forall fun s hs => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hw₀ s hs), mul_one]
    exact mul_le_mul_of_nonneg_left (hf s hs) (hw₀ s hs)

private theorem norm_deriv_limitingBetaG_scaled_le {t s : ℝ} (ht₁ : t < 1) (hs : 0 < s) :
    ‖(s : ℂ) * deriv (limitingBetaG t) (s : ℂ)‖ ≤ (1 - t) * endpointRadialFactor s := by
  have hz : 1 + (s : ℂ) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (.inl (by simp; linarith))
  have hd := ((hasDerivAt_id (s : ℂ)).const_add 1).cpow_const hz (c := ((t - 1 : ℝ) : ℂ))
  have he : deriv (limitingBetaG t) (s : ℂ) =
      ((t - 1 : ℝ) : ℂ) * (limitingBetaG t (s : ℂ) / (1 + (s : ℂ))) := by
    rw [show deriv (limitingBetaG t) (s : ℂ) = _ from hd.deriv]
    simp only [id_eq, mul_one, limitingBetaG]
    rw [cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one]
  rw [he, norm_mul, norm_mul, norm_div, norm_real, norm_real, Real.norm_of_nonneg hs.le,
    Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht₁), neg_sub, ← ofReal_one, ← ofReal_add,
    norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ s * ((1 - t) * (1 / (1 + s))) := by
      gcongr
      exact norm_limitingBetaG_le_one (by simpa using hs.le) ht₁
    _ = _ := by unfold endpointRadialFactor; ring

private theorem norm_normalizedBetaG_scaled_deriv_le {t s : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) (hs : 0 < s) :
    ‖(s : ℂ) * deriv (normalizedBetaG t k) (s : ℂ)‖ ≤
      (1 - t + (1 - t) / (k : ℝ)) * endpointRadialFactor s := by
  have hs' : 0 < (s : ℂ).re := by simpa
  have hη := (differentiableAt_normalizedBetaError ht₁ k hs').hasDerivAt
  have hL := ((differentiableAt_limitingBetaG t hs').hasDerivAt.const_mul (betaD t k : ℂ)).add hη
  have hFun : (fun z => (betaD t k : ℂ) * limitingBetaG t z + normalizedBetaError t k z) =
      normalizedBetaG t k := by
    funext z
    unfold limitingBetaG normalizedBetaError
    ring
  change HasDerivAt (fun z => (betaD t k : ℂ) * limitingBetaG t z + normalizedBetaError t k z) _ _ at hL
  rw [hFun] at hL
  rw [hL.deriv, mul_add, mul_left_comm (s : ℂ)]
  have hd : 0 ≤ betaD t k := by unfold betaD; positivity
  have hd₁ := (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have h1 := norm_deriv_limitingBetaG_scaled_le ht₁ hs
  have h2 := (norm_normalizedBetaError_radial_deriv_le ht ht₁ hk hs).1
  calc
    _ ≤ ‖(betaD t k : ℂ) * ((s : ℂ) * deriv (limitingBetaG t) (s : ℂ))‖ +
      ‖(s : ℂ) * deriv (normalizedBetaError t k) (s : ℂ)‖ := norm_add_le _ _
    _ ≤ (1 - t) * endpointRadialFactor s + ((1 - t) / (k : ℝ)) * endpointRadialFactor s := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hd]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans h1) h2
    _ = _ := by ring

private theorem endpoint_moment_bounds {f : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ s ∈ Ioc (0 : ℝ) 1, ‖f (s : ℂ)‖ ≤ B * endpointRadialFactor s) :
    ‖betaRadialMoment f 1 (fun _ => 1)‖ ≤ (31 / 100) * B ∧
    ‖betaRadialMoment f 1 (fun s => 1 - (s : ℂ))‖ ≤ (12 / 100) * B := by
  have hc := continuousOn_endpointRadialFactor.const_mul B
  have h₁ := norm_endpoint_moment_le (w := fun _ => 1) continuous_const hc (by simp) hf
  have h₂ := norm_endpoint_moment_le (w := fun s => 1 - s) (continuous_const.sub continuous_id)
    hc (fun _ hs => sub_nonneg.mpr hs.2) hf
  simp only [ofReal_one, one_mul, intervalIntegral.integral_const_mul,
    endpointRadialFactor_integrals.1] at h₁
  simp only [ofReal_sub, ofReal_one,
    show ∀ s : ℝ, (1 - s) * (B * endpointRadialFactor s) =
      B * ((1 - s) * endpointRadialFactor s) by intro s; ring,
    intervalIntegral.integral_const_mul, endpointRadialFactor_integrals.2.1] at h₂
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  all_goals nlinarith [mul_nonneg hB (sub_nonneg.mpr Real.log_two_gt_d9.le)]

private theorem norm_deriv_mul_conj_le {f g : ℝ → ℂ} {a b : ℂ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    ‖deriv (fun u => f u * conj (g u)) 0‖ ≤ ‖a‖ * ‖g 0‖ + ‖f 0‖ * ‖b‖ := by
  change ‖deriv (f * (fun u => conj (g u))) 0‖ ≤ _
  rw [(hf.mul (hasDerivAt_conj_real hg)).deriv]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_mul, norm_conj])

private theorem norm_angularErrorNumerator_deriv_le {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 75 ≤ k) :
    ‖deriv (angularErrorNumerator t k) 0‖ < (87 / 100) * ((1 - t) / (k : ℝ)) := by
  let e := (1 - t) / (k : ℝ)
  let δ := 1 - t
  let d : ℂ := betaD t k
  let η := normalizedBetaError t k
  let L := limitingBetaG t
  let g := normalizedBetaG t k
  let J f u := betaRadialMoment f (betaAngle u) (fun _ => 1)
  let W f u := betaRadialMoment f (betaAngle u) (fun s => 1 - (s : ℂ))
  let T f u := betaRadialMoment f (betaAngle u) (fun s => (s : ℂ))
  let R (f : ℂ → ℂ) (z : ℂ) := z * deriv f z
  have hk₀ : 0 < k := by omega
  have hkR : (75 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < δ := sub_pos.mpr ht₁
  have he : 0 < e := by unfold e; positivity
  have heSmall : e < 1 / 75 := by
    unfold e
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hdN : ‖d‖ ≤ 1 := by
    dsimp only [d]
    rw [norm_real, Real.norm_of_nonneg (by unfold betaD; positivity)]
    exact (beta_normalizer_bounds t ht ht₁ k).2.1.le
  have hw : Continuous (fun s : ℝ => 1 - (s : ℂ)) := continuous_const.sub continuous_ofReal
  have hη {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_normalizedBetaError ht₁ k h)
      (fun _ h => norm_normalizedBetaError_le_eps ht ht₁ hk₀ h.le) hw
  have hL {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_limitingBetaG t h)
      (fun _ h => norm_limitingBetaG_le_one h.le ht₁) hw
  have hg {w : ℝ → ℂ} (hw : Continuous w) :=
    angular_moment_hasDerivAt (fun _ h => differentiableAt_normalizedBetaG ht₁ k h)
      (fun _ h => norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀ h.le) hw
  have hJη := (hη (continuous_const (y := (1 : ℂ)))).2
  have hWη := (hη hw).2
  have hJL := (hL (continuous_const (y := (1 : ℂ)))).2
  have hWL := (hL hw).2
  have hWg := (hg hw).2
  have hTη := (hη continuous_ofReal).2
  have hVη := endpoint_moment_bounds (f := η) he.le (fun s hs => by
    have h := norm_normalizedBetaError_le ht ht₁ hk₀ (show 0 ≤ (s : ℂ).re by simpa using hs.1.le)
    have hs₀ := hs.1.le
    simpa [η, e, endpointRadialFactor, ← ofReal_one, ← ofReal_add,
      Real.norm_of_nonneg hs₀, Real.norm_of_nonneg (show 0 ≤ 1 + s by positivity)] using h)
  have hDη := endpoint_moment_bounds (f := R η) he.le (fun s hs =>
    (norm_normalizedBetaError_radial_deriv_le ht ht₁ hk₀ hs.1).1)
  have hDL := endpoint_moment_bounds (f := R L) hδ.le (fun _ hs =>
    norm_deriv_limitingBetaG_scaled_le ht₁ hs.1)
  have hDg := endpoint_moment_bounds (f := R g) (add_nonneg hδ.le he.le) (fun _ hs =>
    norm_normalizedBetaG_scaled_deriv_le ht ht₁ hk₀ hs.1)
  have hVL := norm_limiting_moments ht₁ (r := 1) (by simp) (by simp)
  have hVg : ‖W g 0‖ ≤ 38 / 75 := by
    have h := norm_radial_moment_le (f := g) (r := 1) (w := fun s => 1 - s)
      (B := fun _ => 1 + e) (continuous_const.sub continuous_id) continuous_const
      (fun _ hs => sub_nonneg.mpr hs.2) (fun s hs => by
        simp only [mul_one]
        exact norm_normalizedBetaG_le_one_add_eps ht ht₁ hk₀ (by simpa using hs.1))
    have hI : (∫ s : ℝ in 0..1, (1 - s) * (1 + e)) = (1 + e) / 2 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub,
        intervalIntegral.integral_const, integral_id]
      · norm_num
        ring
      · exact continuous_const.intervalIntegrable 0 1
      · exact continuous_id.intervalIntegrable 0 1
    rw [hI] at h
    rw [show W g 0 = betaRadialMoment g 1 (fun s => ((1 - s : ℝ) : ℂ)) by
      simp [W, ofReal_sub]]
    linarith
  have hB₁ : ‖deriv (fun u => J η u * conj (W g u)) 0‖ ≤
      ((31 / 100) * (38 / 75) + (31 / 100) * ((12 / 100) * (δ + e))) * e := by
    refine (norm_deriv_mul_conj_le hJη hWg).trans ?_
    simp only [norm_mul, norm_neg, norm_I, mul_one]
    have hJ := hVη.1
    have hD := hDη.1
    have hW : ‖betaRadialMoment (R g) 1 (fun s => 1 - (s : ℂ))‖ ≤ (12 / 100) * (δ + e) := hDg.2
    change ‖betaRadialMoment (R η) 1 (fun _ => 1)‖ * ‖W g 0‖ +
      ‖J η 0‖ * ‖betaRadialMoment (R g) 1 (fun s => 1 - (s : ℂ))‖ ≤ _
    have hJ₀ : ‖J η 0‖ ≤ (31 / 100) * e := by simpa [J] using hJ
    calc
      _ ≤ ((31 / 100) * e) * (38 / 75) + ((31 / 100) * e) * ((12 / 100) * (δ + e)) := by gcongr
      _ = _ := by ring
  have hB₂ : ‖deriv (fun u => J L u * conj (W η u)) 0‖ ≤
      ((31 / 100) * δ * (12 / 100) + 12 / 100) * e := by
    refine (norm_deriv_mul_conj_le hJL hWη).trans ?_
    simp only [norm_mul, norm_neg, norm_I, mul_one]
    have hJ : ‖J L 0‖ ≤ 1 := by simpa [J] using hVL.1
    have hW : ‖W η 0‖ ≤ (12 / 100) * e := by simpa [W] using hVη.2
    have hD : ‖betaRadialMoment (R L) 1 (fun _ => 1)‖ ≤ (31 / 100) * δ := hDL.1
    have hW' := hDη.2
    change ‖betaRadialMoment (R L) 1 (fun _ => 1)‖ * ‖W η 0‖ +
      ‖J L 0‖ * ‖betaRadialMoment (R η) 1 (fun s => 1 - (s : ℂ))‖ ≤ _
    calc
      _ ≤ ((31 / 100) * δ) * ((12 / 100) * e) + 1 * ((12 / 100) * e) := by gcongr
      _ = _ := by ring
  have hB₃ : ‖deriv (fun u => J L u * conj (W L u)) 0‖ ≤ (275 / 1000) * δ := by
    refine (norm_deriv_mul_conj_le hJL hWL).trans ?_
    simp only [norm_mul, norm_neg, norm_I, mul_one]
    have hJ : ‖J L 0‖ ≤ 1 := by simpa [J] using hVL.1
    have hW : ‖W L 0‖ ≤ 1 / 2 := by simpa [W] using hVL.2.1
    have hD := hDL.1
    have hW' := hDL.2
    change ‖betaRadialMoment (R L) 1 (fun _ => 1)‖ * ‖W L 0‖ +
      ‖J L 0‖ * ‖betaRadialMoment (R L) 1 (fun s => 1 - (s : ℂ))‖ ≤ _
    calc
      _ ≤ ((31 / 100) * δ) * (1 / 2) + 1 * ((12 / 100) * δ) := by gcongr
      _ = _ := by ring
  have hA : ‖deriv (fun u => betaAngle u * T η u) 0‖ ≤ (31 / 100) * e := by
    change ‖deriv (betaAngle * T η) 0‖ ≤ _
    rw [((betaAngle_hasDerivAt 0).mul hTη).deriv]
    simp only [betaAngle_zero, one_mul]
    have hInt := (hη continuous_ofReal).1
    have hηInt := (radial_error_integrable ht ht₁ hk₀ (r := 1)
      (by simp) one_ne_zero).continuousOn_mul continuous_ofReal.continuousOn
    have hSum : betaRadialMoment (fun z => η z + R η z) 1 (fun s => (s : ℂ)) =
        betaRadialMoment η 1 (fun s => (s : ℂ)) +
          betaRadialMoment (R η) 1 (fun s => (s : ℂ)) := by
      unfold betaRadialMoment
      simp only [mul_add]
      exact intervalIntegral.integral_add hηInt (by simpa only [mul_one] using hInt)
    have hD : -I * betaRadialMoment η 1 (fun s => (s : ℂ)) +
        betaRadialMoment (R η) 1 (fun s => (s : ℂ)) * -I =
        betaRadialMoment (fun z => η z + R η z) 1 (fun s => (s : ℂ)) * -I := by
      rw [hSum]
      ring
    rw [hD, norm_mul, norm_neg, norm_I, mul_one]
    have hG : ContinuousOn (fun s : ℝ => s / (1 + s)^2) (Icc 0 1) :=
      continuous_id.continuousOn.div ((continuous_const.add continuous_id).pow 2).continuousOn
        (fun _ hs => pow_ne_zero _ (by dsimp; linarith [hs.1]))
    have hN := norm_endpoint_moment_le (f := fun z => η z + R η z) (w := id)
      continuous_id ((continuousOn_endpointRadialFactor.add hG).const_mul e)
      (fun _ hs => hs.1.le) (fun _ hs => (norm_normalizedBetaError_radial_deriv_le ht ht₁ hk₀ hs.1).2)
    change ‖betaRadialMoment (fun z => η z + R η z) 1 (fun s => (s : ℂ))‖ ≤
      ∫ s : ℝ in 0..1, s * (e * (endpointRadialFactor s + s / (1 + s)^2)) at hN
    simp only [show ∀ s : ℝ, s * (e * (endpointRadialFactor s + s / (1 + s)^2)) =
        e * (s * (endpointRadialFactor s + s / (1 + s)^2)) by intro s; ring,
      intervalIntegral.integral_const_mul, endpointRadialFactor_integrals.2.2] at hN
    exact hN.trans (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr Real.log_two_gt_d9.le)])
  have hA' := (betaAngle_hasDerivAt 0).mul hTη
  have hB₁' := hJη.mul (hasDerivAt_conj_real hWg)
  have hB₂' := hJL.mul (hasDerivAt_conj_real hWη)
  have hB₃' := hJL.mul (hasDerivAt_conj_real hWL)
  have hAll := (hA'.add ((hB₁'.add (hB₂'.const_mul d)).const_mul (t : ℂ))).add
    (hB₃'.const_mul ((t : ℂ) * d * (d - 1)))
  have hDeriv :
      deriv (angularErrorNumerator t k) 0 =
        deriv (fun u => betaAngle u * T η u) 0 +
        (t : ℂ) * (deriv (fun u => J η u * conj (W g u)) 0 +
          d * deriv (fun u => J L u * conj (W η u)) 0) +
        ((t : ℂ) * d * (d - 1)) * deriv (fun u => J L u * conj (W L u)) 0 := by
    change _ = deriv (betaAngle * T η) 0 +
      (t : ℂ) * (deriv (J η * (fun u => conj (W g u))) 0 +
        d * deriv (J L * (fun u => conj (W η u))) 0) +
      ((t : ℂ) * d * (d - 1)) * deriv (J L * (fun u => conj (W L u))) 0
    rw [hA'.deriv, hB₁'.deriv, hB₂'.deriv, hB₃'.deriv]
    have hF : (fun u => betaAngle u * T η u +
          (t : ℂ) * (J η u * conj (W g u) + d * (J L u * conj (W η u))) +
          ((t : ℂ) * d * (d - 1)) * (J L u * conj (W L u))) =
        angularErrorNumerator t k := by
      funext u
      simp only [angularErrorNumerator, J, W, T, d, η, L, g]
      ring
    rw [← hF]
    exact hAll.deriv
  have hCoeff : ‖(t : ℂ) * d * (d - 1)‖ ≤ 1 / (k : ℝ) := betaD_sub_one_bound ht ht₁ hk₀
  let A := deriv (fun u => betaAngle u * T η u) 0
  let B₁ := deriv (fun u => J η u * conj (W g u)) 0
  let B₂ := deriv (fun u => J L u * conj (W η u)) 0
  let B₃ := deriv (fun u => J L u * conj (W L u)) 0
  let c := (t : ℂ) * d * (d - 1)
  rw [hDeriv]
  change ‖A + (t : ℂ) * (B₁ + d * B₂) + c * B₃‖ < (87 / 100) * e
  -- The factors t(1-t) and t e share the unused part of the t-linear bound.
  have htδ : t * δ ≤ δ := mul_le_of_le_one_left hδ.le ht₁.le
  have hte : t * (δ + e) ≤ (76 / 75) * δ := by
    have hsmall : e ≤ δ / 75 := by
      change (1 - t) / (k : ℝ) ≤ (1 - t) / 75
      exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
    exact (mul_le_of_le_one_left (by positivity : 0 ≤ δ + e) ht₁.le).trans
      (by linarith only [hsmall])
  have hFirst : ‖(t : ℂ) * (B₁ + d * B₂)‖ ≤
      ((31 / 100) * (38 / 75) + 12 / 100) * e := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    have hB : ‖B₁ + d * B₂‖ ≤ ‖B₁‖ + ‖B₂‖ := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hdN
    have h := mul_le_mul_of_nonneg_left (hB.trans (add_le_add hB₁ hB₂)) ht.le
    have h₁ := mul_le_mul_of_nonneg_right htδ he.le
    have h₂ := mul_le_mul_of_nonneg_right hte he.le
    have h₃ := mul_nonneg hδ.le he.le
    dsimp only [δ] at h₁ h₂ h₃
    nlinarith only [h, h₁, h₂, h₃]
  have hLast : ‖c * B₃‖ ≤ (275 / 1000) * e := by
    rw [norm_mul]
    calc
      _ ≤ (1 / (k : ℝ)) * ((275 / 1000) * δ) :=
        mul_le_mul hCoeff hB₃ (norm_nonneg _) (by positivity)
      _ = _ := by unfold e δ; ring
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hA hFirst)) hLast)).trans_lt (by linarith)

end

public noncomputable section

/-- The removable angular value of the smooth error at the source endpoint
(u=0), which corresponds to (x=-1). -/
def normalizedBetaSmoothErrorAtZero (t : ℝ) (k : ℕ) : ℝ :=
  -(deriv (angularErrorNumerator t k) 0).im

/-- The smooth error approaches its angular endpoint value from both sides. -/
theorem tendsto_normalizedBetaSmoothError_endpoint {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun u : ℝ => normalizedBetaSmoothCorrelation t k u -
      betaD t k * limitingCorrelationIntegral t (-Real.cos u))
      (𝓝[≠] 0) (𝓝 (normalizedBetaSmoothErrorAtZero t k)) := by
  have hd := (angularErrorNumerator_differentiableAt ht ht₁ hk).hasDerivAt
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).neg
  have h := hasDerivAt_div_sin_limit hi (by
    change -(angularErrorNumerator t k 0).im = 0
    rw [angularErrorNumerator_im_zero, neg_zero])
  apply h.congr'
  have hcos : ∀ᶠ u : ℝ in 𝓝[≠] 0, 0 < Real.cos u :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Real.continuous_cos).mem_nhds (by simp))
  have hπ : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  filter_upwards [hcos, hπ, self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with u hu huπ hne
  have hsin : Real.sin u ≠ 0 := fun h =>
    hne ((Real.sin_eq_zero_iff_of_lt_of_lt huπ.1 huπ.2).mp h)
  exact (smooth_error_eq_of_sin_ne_zero ht ht₁ hk hsin hu.le).symm

private theorem smooth_error_endpoint_bound_of_degree {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 75 ≤ k) :
    |normalizedBetaSmoothErrorAtZero t k| < (87 / 100) * ((1 - t) / (k : ℝ)) := by
  rw [normalizedBetaSmoothErrorAtZero, abs_neg]
  exact (abs_im_le_norm _).trans_lt (norm_angularErrorNumerator_deriv_le ht ht₁ hk)

private theorem smooth_error_endpoint_bound_refined {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 111 ≤ k) :
    |normalizedBetaSmoothErrorAtZero t k| < (87 / 100) * ((1 - t) / (k : ℝ)) :=
  smooth_error_endpoint_bound_of_degree ht ht₁ (by omega : 75 ≤ k)

private theorem smooth_error_endpoint_bound {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 115 ≤ k) :
    |normalizedBetaSmoothErrorAtZero t k| < (94 / 100) * ((1 - t) / (k : ℝ)) := by
  refine (smooth_error_endpoint_bound_of_degree ht ht₁ (by omega : 75 ≤ k)).trans_le ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- For (n=k+2≥131), the removable smooth error is strictly below
(0.94(1-t)/k) in absolute value. -/
theorem abs_normalizedBetaSmoothErrorAtZero_lt {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 129 ≤ k) :
    |normalizedBetaSmoothErrorAtZero t k| < (94 / 100) * ((1 - t) / (k : ℝ)) := by
  exact smooth_error_endpoint_bound ht ht₁ (by omega : 115 ≤ k)

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
