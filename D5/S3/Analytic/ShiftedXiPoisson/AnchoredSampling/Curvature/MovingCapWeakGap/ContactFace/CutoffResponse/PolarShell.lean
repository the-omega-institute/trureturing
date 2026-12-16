/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Elliptic polar integration of clipped planar energy shells. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell

noncomputable section

open Set MeasureTheory Real
open Real Set
open MeasureTheory Filter Topology
open Set MeasureTheory Filter Real Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell

private theorem ellipse_tangent_cleanup {H D : ℝ} (hH : 0 < H) (hD : 0 < D) :
    let a := H * D / (H + D)
    let A := √a / √H
    let B := √a / √D
    let cut (θ : ℝ) := A * cos θ - B * sin θ
    (∀ θ : ℝ, cut θ ≤ 1) ∧ (volume : Measure ℝ) (Ioo (-π) π ∩ {θ | cut θ = 1}) = 0 := by
  intro a A B cut
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := div_pos (sqrt_pos.mpr ha) (sqrt_pos.mpr hH)
  have hB : 0 < B := div_pos (sqrt_pos.mpr ha) (sqrt_pos.mpr hD)
  have hSum : A^2 + B^2 = 1 := by
    dsimp only [A, B]
    rw [div_pow, div_pow, sq_sqrt ha.le, sq_sqrt hH.le, sq_sqrt hD.le]
    dsimp only [a]
    field_simp
    ring
  have hAlgebra (θ : ℝ) : 2 * (1 - cut θ) = (cos θ - A)^2 + (sin θ + B)^2 := by
    dsimp [cut]
    linarith only [hSum, sin_sq_add_cos_sq θ, show
      (cos θ - A)^2 + (sin θ + B)^2 =
        cos θ^2 + sin θ^2 + (A^2 + B^2) - 2 * (A * cos θ - B * sin θ) by ring]
  have hLe (θ : ℝ) : cut θ ≤ 1 := by
    linarith only [hAlgebra θ, sq_nonneg (cos θ - A), sq_nonneg (sin θ + B)]
  refine ⟨hLe, ?_⟩
  let tang := Ioo (-π) π ∩ {θ | cut θ = 1}
  have hT (θ : ℝ) (hθ : θ ∈ tang) : cos θ = A ∧ sin θ = -B ∧ -θ ∈ Icc 0 π := by
    have hEq : cut θ = 1 := hθ.2
    have hP := hAlgebra θ
    have hC : cos θ = A := by
      nlinarith only [hP, hEq, sq_nonneg (sin θ + B), sq_nonneg (cos θ - A)]
    have hS : sin θ = -B := by
      nlinarith only [hP, hEq, sq_nonneg (sin θ + B), sq_nonneg (cos θ - A)]
    have hN : θ < 0 := by
      by_contra! hN
      have hPos := sin_nonneg_of_nonneg_of_le_pi hN hθ.1.2.le
      linarith only [hB, hS, hPos]
    exact ⟨hC, hS, neg_nonneg.mpr hN.le, (neg_le).2 hθ.1.1.le⟩
  by_cases hEmpty : tang = ∅
  · change volume tang = 0
    simp [hEmpty]
  · obtain ⟨θ, hθ⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    have hOne : tang ⊆ ({θ} : Set ℝ) := by
      intro z hz
      have hz' := hT z hz
      have hθ' := hT θ hθ
      have hCos : cos (-z) = cos (-θ) := by rw [cos_neg, cos_neg, hz'.1, hθ'.1]
      have hEq := strictAntiOn_cos.injOn hz'.2.2 hθ'.2.2 hCos
      exact Set.mem_singleton_iff.mpr (neg_injective hEq)
    change volume tang = 0
    exact measure_mono_null hOne (measure_singleton θ)

private theorem polar_cutoff_coefficient {H D G k : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) :
    let a := H * D / (H + D)
    let radialWeight (r θ : ℝ) := 8 * D * k * r * |sin θ| / (√D * G) * (r / (√H * √D))
    (∫ θ in (-π)..π, radialWeight (√a) θ / (2 * √a)) = 16 * k * √a / (G * √H) := by
  intro a W
  have ha : 0 < a := by dsimp [a]; positivity
  let K := 4 * k * √a / (G * √H)
  have hForm (x : ℝ) : W (√a) x / (2 * √a) = K * |sin x| := by
    dsimp only [W, K]
    have hD₀ : √D ≠ 0 := (sqrt_pos.mpr hD).ne'
    have hH₀ : √H ≠ 0 := (sqrt_pos.mpr hH).ne'
    have ha₀ : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
    field_simp [hD₀, hH₀, ha₀, hG.ne']
    rw [Real.sq_sqrt hD.le]
    ring
  simp only [hForm]
  rw [intervalIntegral.integral_const_mul]
  have hNeg : ∫ θ in (-π)..0, |sin θ| = 2 := by
    calc
      _ = ∫ θ in (-π)..0, -(sin θ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (neg_nonpos.mpr pi_pos.le)]
        intro x hx
        exact abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1)
      _ = 2 := by rw [intervalIntegral.integral_neg, integral_sin]; norm_num
  have hPos : ∫ θ in (0:ℝ)..π, |sin θ| = 2 := by
    calc
      _ = ∫ θ in (0:ℝ)..π, sin θ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le pi_pos.le]
        intro x hx
        exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
      _ = 2 := by rw [integral_sin]; norm_num
  have hAbs : (∫ θ in (-π)..π, |sin θ|) = 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_sin.abs.intervalIntegrable (-π) 0) (continuous_sin.abs.intervalIntegrable 0 π)]
    rw [hNeg, hPos]
    norm_num
  rw [hAbs]
  dsimp [K]
  ring



private theorem polar_shell_integrals_tendsto {I : Type*} {F : Filter I} [F.IsCountablyGenerated]
    {H D G k Δ B : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G)
    {shell : I → ℝ × ℝ → ℝ} :
    let a := H * D / (H + D)
    let μ := (volume : Measure ℝ).restrict (Ioo (-π) π)
    let ν := (volume : Measure ℝ).restrict (Icc 0 1)
    let density (θ : ℝ) := (8 * D * k * √a * |sin θ| / (√D * G) * (√a / (√H * √D))) / (2 * √a)
    (∀ᶠ i in F, AEStronglyMeasurable (shell i) (μ.prod ν)) →
    (∀ᶠ i in F, ∀ᵐ z ∂μ.prod ν, ‖shell i z‖ ≤ B) →
    (∀ᵐ z ∂μ.prod ν, Tendsto (fun i => shell i z) F (𝓝 (density z.1 * Δ))) →
    Tendsto (fun i => ∫ z, shell i z ∂μ.prod ν) F (𝓝 ((16 * k * √a / (G * √H)) * Δ)) := by
  intro a μ ν density hMeas hBound hPoint
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    exact (measure_mono Ioo_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hInt : Integrable (fun _ : ℝ × ℝ => B) (μ.prod ν) := integrable_const B
  have hConv := tendsto_integral_filter_of_dominated_convergence (fun _ => B) hMeas hBound hInt hPoint
  have hValue : (∫ z, density z.1 * Δ ∂μ.prod ν) = (16 * k * √a / (G * √H)) * Δ := by
    rw [integral_prod_mul (μ := μ) (ν := ν) density (fun _ : ℝ => Δ), integral_const, smul_eq_mul]
    have hν : ν.real univ = 1 := by
      simp [ν, measureReal_restrict_apply MeasurableSet.univ]
    rw [hν, one_mul]
    congr 1
    change (∫ θ in Ioo (-π) π, density θ) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith only [pi_pos])]
    exact polar_cutoff_coefficient hH hD hG
  rw [hValue] at hConv
  exact hConv

private theorem normalized_elliptic_shell_tendsto
    {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    {H D G k Δ R K : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) (hk : 0 ≤ k)
    (hΔ : 0 < Δ) (hK : 0 ≤ K)
    {f f' weight : ι → ℝ × ℝ → ℝ → ℝ}
    {b₁ b₂ step err cap : ι → ℝ} :
    let a := H * D / (H + D)
    let angles := Ioo (-π) π
    let samples := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict samples
    let angleCut (θ : ℝ) := cos θ / √H - sin θ / √D
    let modelWeight (θ r : ℝ) := 8 * D * k * r * |sin θ| / (√D * G) * (r / (√H * √D))
    let shell (i : ι) (z : ℝ × ℝ) :=
      {r | r ∈ Icc 0 R ∧ b₁ i ≤ f i z r ∧ f i z r < b₂ i} ∩ {r | r * angleCut z.1 ≤ cap i}
    let mass (i : ι) (z : ℝ × ℝ) := (∫ r in shell i z, weight i z r) / step i
    √a < R → Tendsto cap F (𝓝 1) →
    Tendsto b₁ F (𝓝 a) → Tendsto b₂ F (𝓝 a) → Tendsto step F (𝓝 0) → Tendsto err F (𝓝 0) →
    (∀ᶠ i in F, AEStronglyMeasurable (mass i) (μ.prod ν)) →
    (∀ᶠ i in F, 0 < step i ∧ 0 ≤ err i ∧ b₂ i - b₁ i = step i * Δ ∧
      ∀ z ∈ angles ×ˢ samples, ContinuousOn (weight i z) (Icc 0 R) ∧
        ∀ r ∈ Icc 0 R, |f i z r - r^2| ≤ err i ∧ HasDerivAt (f i z) (f' i z r) r ∧
          |f' i z r - 2 * r| ≤ err i ∧ |weight i z r - modelWeight z.1 r| ≤ err i ∧
          0 ≤ weight i z r ∧ weight i z r ≤ K) →
    Tendsto (fun i => ∫ z, mass i z ∂μ.prod ν) F (𝓝 ((16 * k * √a / (G * √H)) * Δ)) := by
  intro a angles samples μ ν angleCut modelWeight shell mass hR hc hb₁ hb₂ hs he hMeas hData
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₀ : 0 < √a := sqrt_pos.mpr ha
  have hR₀ := hr₀.le.trans hR.le
  have hCutForm (θ : ℝ) :
      √a * angleCut θ = √a / √H * cos θ - (√a / √D) * sin θ := by dsimp [angleCut]; ring
  have hGoodθ : ∀ᵐ θ ∂μ, √a * angleCut θ < 1 := by
    obtain ⟨hLe, hNull⟩ := ellipse_tangent_cleanup hH hD
    have hNull' : μ {θ | √a * angleCut θ = 1} = 0 := by
      change (volume : Measure ℝ).restrict angles {θ | √a * angleCut θ = 1} = 0
      have hMeas : Measurable (fun θ => √a * angleCut θ) := by unfold angleCut; fun_prop
      have hSet : MeasurableSet {θ | √a * angleCut θ = 1} := hMeas (measurableSet_singleton 1)
      rw [Measure.restrict_apply hSet, inter_comm]
      simpa only [angles, hCutForm] using hNull
    have hNe : ∀ᵐ θ ∂μ, √a * angleCut θ ≠ 1 := by
      rw [ae_iff]
      simpa only [not_not] using hNull'
    exact hNe.mono fun θ h => lt_of_le_of_ne (hCutForm θ ▸ hLe θ) h
  have hGood : ∀ᵐ z ∂μ.prod ν, z ∈ angles ×ˢ samples ∧ √a * angleCut z.1 < 1 := by
    have hMeas : Measurable (fun z : ℝ × ℝ => √a * angleCut z.1) := by unfold angleCut; fun_prop
    have hSet : MeasurableSet {z : ℝ × ℝ | z ∈ angles ×ˢ samples ∧ √a * angleCut z.1 < 1} :=
      (measurableSet_Ioo.prod measurableSet_Icc).inter
        (measurableSet_lt hMeas measurable_const)
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := angles) measurableSet_Ioo, hGoodθ] with θ hθ hcut
    exact (ae_restrict_mem (μ := volume) (s := samples) measurableSet_Icc).mono fun u hu => ⟨⟨hθ, hu⟩, hcut⟩
  refine polar_shell_integrals_tendsto hH hD hG
    (B := K * (Δ / √(a / 2))) hMeas ?_ ?_
  · let E (i : ι) := max |b₁ i - a| |b₂ i - a| + err i + step i
    have hE : Tendsto E F (𝓝 0) := by
      have h₁ : Tendsto (fun i => |b₁ i - a|) F (𝓝 0) := by simpa only [sub_self, abs_zero] using (hb₁.sub_const a).abs
      have h₂ : Tendsto (fun i => |b₂ i - a|) F (𝓝 0) := by simpa only [sub_self, abs_zero] using (hb₂.sub_const a).abs
      simpa only [add_zero, max_self] using ((h₁.max h₂).add he).add hs
    have hTop : Tendsto (fun i => a + E i) F (𝓝 a) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hE
    have hSquare : a < R^2 := by
      rw [← sq_sqrt ha.le, sq_lt_sq, abs_of_nonneg hr₀.le, abs_of_nonneg hR₀]
      exact hR
    filter_upwards [hData, hE.eventually (Iio_mem_nhds (half_pos ha)),
      he.eventually (Iio_mem_nhds (sqrt_pos.mpr (half_pos ha))),
      hTop.eventually (Iio_mem_nhds hSquare)] with i h hErr hDer hBound
    filter_upwards [hGood] with z hz
    obtain ⟨hStep, hErr₀, hGap, hAll⟩ := h
    obtain ⟨hCont, hRates⟩ := hAll z hz.1
    have hTop' : a + max |b₁ i - a| |b₂ i - a| + err i + step i ≤ R^2 := by
      change a + E i < R^2 at hBound
      dsimp [E] at hBound
      linarith only [hBound]
    rw [Real.norm_eq_abs]
    exact normalized_clipped_quadratic_shell_le ha hR₀ hΔ.le hStep hErr₀ hK hGap
      hDer.le hErr.le hTop' hCont
      (fun r hr => let h := hRates r hr; ⟨h.1, h.2.1, h.2.2.1,
        (abs_of_nonneg h.2.2.2.2.1).symm ▸ h.2.2.2.2.2⟩)
  · filter_upwards [hGood] with z hz
    have hContinuous : Continuous (modelWeight z.1) := by unfold modelWeight; fun_prop
    have hNonneg : 0 ≤ modelWeight z.1 (√a) := by unfold modelWeight; positivity
    have hLocal : ∀ᶠ i in F, 0 < step i ∧ 0 ≤ err i ∧ b₂ i - b₁ i = step i * Δ ∧
        ContinuousOn (weight i z) (Icc 0 R) ∧ ∀ r ∈ Icc 0 R,
          |f i z r - r^2| ≤ err i ∧ HasDerivAt (f i z) (f' i z r) r ∧
            |f' i z r - 2 * r| ≤ err i ∧ |weight i z r - modelWeight z.1 r| ≤ err i ∧ 0 ≤ weight i z r :=
      hData.mono fun i h => by
        obtain ⟨hStep, hErr, hGap, hAll⟩ := h
        obtain ⟨hCont, hRates⟩ := hAll z hz.1
        exact ⟨hStep, hErr, hGap, hCont, fun r hr =>
          let h := hRates r hr
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩
    have h := normalized_clipped_quadratic_shell_tendsto ha hR hΔ hc hz.2.ne
      hContinuous hNonneg hb₁ hb₂ hs he hLocal
    rw [ite_eq_left hz.2] at h
    convert h using 2
    dsimp only [modelWeight]
    ring

private theorem weighted_secant_error {w w₀ slope slope₀ ε δ : ℝ}
    (hs : 0 < slope₀) (hs' : slope₀ / 2 ≤ slope)
    (hw : |w - w₀| ≤ ε) (hDiff : |slope - slope₀| ≤ δ) :
    |w / slope - w₀ / slope₀| ≤ (2/slope₀) * ε + (2*|w₀|/slope₀^2) * δ := by
  have hSlope : 0 < slope := (half_pos hs).trans_le hs'
  have hε : 0 ≤ ε := (abs_nonneg _).trans hw
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hDiff
  have hInv : 1 / slope ≤ 2 / slope₀ := by
    rw [div_le_div_iff₀ hSlope hs]
    linarith only [hs']
  have hFirst : |(w-w₀)/slope| ≤ (2/slope₀)*ε := by
    rw [one_div] at hInv
    rw [abs_div,abs_of_pos hSlope, div_eq_mul_inv, mul_comm]
    exact mul_le_mul hInv hw (abs_nonneg _) (by positivity)
  have hSecond : |w₀*(slope₀-slope)/(slope*slope₀)| ≤ (2*|w₀|/slope₀^2)*δ := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos hSlope hs),abs_sub_comm slope₀ slope]
    calc
      _ = (1/slope) * (|w₀|/slope₀) * |slope-slope₀| := by ring
      _ ≤ (2/slope₀) * (|w₀|/slope₀) * δ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hInv (by positivity)) hDiff (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [show w / slope - w₀ / slope₀ = (w-w₀)/slope + w₀*(slope₀-slope)/(slope*slope₀) by
    field_simp; ring]
  exact (abs_add_le ..).trans (add_le_add hFirst hSecond)


open Set MeasureTheory

private theorem interval_band_weight_error {f f' weight : ℝ → ℝ}
    {r₁ r₂ slope₀ w₀ ε δ : ℝ} (hr : r₁ < r₂)
    (hs : 0 < slope₀)
    (hDeriv : ∀ r ∈ Icc r₁ r₂, HasDerivAt f (f' r) r)
    (hSlope : ∀ r ∈ Ioo r₁ r₂, slope₀ / 2 ≤ f' r ∧ |f' r-slope₀| ≤ δ)
    (hCont : ContinuousOn weight (Icc r₁ r₂))
    (hW : ∀ r ∈ Icc r₁ r₂, |weight r-w₀| ≤ ε) :
    |(∫ r in Ico r₁ r₂, weight r) / (f r₂-f r₁) - w₀/slope₀| ≤
      (2/slope₀)*ε + (2*|w₀|/slope₀^2)*δ := by
  let p := r₂-r₁
  have hp : 0 < p := sub_pos.mpr hr
  let v := ∫ r in r₁..r₂, weight r
  have hV : (∫ r in Ico r₁ r₂, weight r) = v := by
    dsimp [v]
    rw [intervalIntegral.integral_of_le hr.le, integral_Ico_eq_integral_Ioc]
  let W := v / p
  have hInt : IntervalIntegrable weight volume r₁ r₂ := hCont.intervalIntegrable_of_Icc hr.le
  have hErrInt : |v-p*w₀| ≤ p*ε := by
    have hi : IntervalIntegrable (fun r => weight r-w₀) volume r₁ r₂ := hInt.sub intervalIntegrable_const
    have hEq : (∫ r in r₁..r₂, weight r-w₀) = v - p*w₀ := by
      rw [intervalIntegral.integral_sub hInt intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
    rw [← hEq]
    calc
      _ ≤ ∫ r in r₁..r₂, |weight r-w₀| := intervalIntegral.abs_integral_le_integral_abs hr.le
      _ ≤ ∫ _ in r₁..r₂, ε := intervalIntegral.integral_mono_on hr.le hi.abs intervalIntegrable_const hW
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
  have hErr : |W-w₀| ≤ ε := by
    rw [show W-w₀ = (v-p*w₀)/p by dsimp [W]; field_simp, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    simpa only [mul_comm] using hErrInt
  have hFC : ContinuousOn f (Icc r₁ r₂) :=
    fun r h => (hDeriv r h).continuousAt.continuousWithinAt
  obtain ⟨c,hc,hRate⟩ := exists_hasDerivAt_eq_slope f f' hr hFC
    (fun r h => hDeriv r (Ioo_subset_Icc_self h))
  obtain ⟨hLower,hSlopeErr⟩ := hSlope c hc
  have hRatio := weighted_secant_error hs hLower hErr hSlopeErr
  rw [hV,show v/(f r₂-f r₁) = W/f' c by rw [hRate]; dsimp [W,p]; field_simp]
  exact hRatio


open private radial_shell_interval from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell
private theorem clipped_interval_band_weight_error
    {f f' weight : ℝ → ℝ}
    {lo hi b₁ b₂ slope₀ w₀ ε δ S Wmax : ℝ}
    (hlo : lo ≤ hi) (hb : b₁ < b₂)
    (hStart : f lo < b₁) (hEnd : b₂ < f hi)
    (hs : 0 < slope₀) (hWmax : 0 ≤ Wmax)
    (hDeriv : ∀ r ∈ Icc lo hi, HasDerivAt f (f' r) r)
    (hSlope : ∀ r ∈ Ioo lo hi, slope₀ / 2 ≤ f' r ∧ |f' r-slope₀| ≤ δ)
    (hCont : ContinuousOn weight (Icc lo hi))
    (hWeight : ∀ r ∈ Icc lo hi, |weight r| ≤ Wmax ∧ |weight r-w₀| ≤ ε) :
    let shell := {r | r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂}
    let A := shell ∩ Iic S
    (|∫ r in A, weight r| / (b₂-b₁) ≤ 2*Wmax/slope₀) ∧
      (shell ⊆ Iic S →
      |(∫ r in A, weight r) / (b₂-b₁) - w₀/slope₀| ≤
      (2/slope₀)*ε + (2*|w₀|/slope₀^2)*δ) := by
  intro shell A
  have hLo := half_pos hs
  have hRate (r) (hr : r ∈ Ioo lo hi) : slope₀/2 ≤ f' r ∧ f' r ≤ slope₀+δ :=
    ⟨(hSlope r hr).1, by have := (abs_le.mp (hSlope r hr).2).2; linarith⟩
  obtain ⟨r₁,r₂,hr₁,hr₂,he₁,he₂,hEq,hWidth,_⟩ :=
    radial_shell_interval hlo hb hStart hEnd hLo hDeriv hRate
  have hMono := strictMonoOn_of_deriv_pos (convex_Icc lo hi)
    (fun r hr => (hDeriv r hr).continuousAt.continuousWithinAt) (by
      rw [interior_Icc]
      intro r hr
      rw [(hDeriv r (Ioo_subset_Icc_self hr)).deriv]
      exact hLo.trans_le (hSlope r hr).1)
  have hr : r₁ < r₂ := (hMono.lt_iff_lt hr₁ hr₂).mp (by rwa [he₁,he₂])
  have hSub : Icc r₁ r₂ ⊆ Icc lo hi := Icc_subset_Icc hr₁.1 hr₂.2
  have hFin : (volume : Measure ℝ) A ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_Ico_lt_top : volume (Ico r₁ r₂) < ⊤).ne
    exact measure_mono (show A ⊆ Ico r₁ r₂ from hEq ▸ inter_subset_left)
  have hInt : IntegrableOn weight A := by
    apply ((hCont.mono hSub).integrableOn_compact isCompact_Icc).mono_set
    exact (show A ⊆ Ico r₁ r₂ from hEq ▸ inter_subset_left).trans Ico_subset_Icc_self
  have hB : |∫ r in A, weight r| ≤ Wmax*(r₂-r₁) := by
    let _ : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hFin
    have hAmeas : MeasurableSet A := by
      change MeasurableSet ({r | r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂} ∩ Iic S)
      rw [hEq]
      exact measurableSet_Ico.inter measurableSet_Iic
    have hAE : ∀ᵐ r ∂volume.restrict A, |weight r| ≤ Wmax := by
      filter_upwards [ae_restrict_mem hAmeas] with r hrA
      have hrI : r ∈ Ico r₁ r₂ := hEq ▸ hrA.1
      exact (hWeight r (hSub (Ico_subset_Icc_self hrI))).1
    have hMeasure : volume.real A ≤ r₂-r₁ := by
      have hDom : volume.real A ≤ volume.real (Ico r₁ r₂) :=
        ENNReal.toReal_mono (measure_Ico_lt_top : volume (Ico r₁ r₂) < ⊤).ne
          (measure_mono (show A ⊆ Ico r₁ r₂ from hEq ▸ inter_subset_left))
      rwa [Real.volume_real_Ico_of_le hr.le] at hDom
    calc
      _ ≤ ∫ r in A, |weight r| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in A, Wmax := integral_mono_ae hInt.abs (integrable_const _) hAE
      _ = volume.real A * Wmax := by simp [smul_eq_mul]
      _ ≤ _ := (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left hMeasure hWmax)
  refine ⟨(div_le_iff₀ (sub_pos.mpr hb)).mpr ?_, ?_⟩
  · have hLength : r₂-r₁ ≤ (b₂-b₁)/(slope₀/2) := by rw [le_div_iff₀ hLo, mul_comm]; exact hWidth
    apply hB.trans
    calc
      _ ≤ Wmax*((b₂-b₁)/(slope₀/2)) := mul_le_mul_of_nonneg_left hLength hWmax
      _ = _ := by ring
  · intro hFull
    rw [show A = Ico r₁ r₂ from (inter_eq_left.mpr hFull).trans hEq,←he₁,←he₂]
    exact interval_band_weight_error hr hs (fun r hr => hDeriv r (hSub hr))
      (fun r hr => hSlope r ⟨hr₁.1.trans_lt hr.1,hr.2.trans_le hr₂.2⟩)
      (hCont.mono hSub) (fun r hr => (hWeight r (hSub hr)).2)


open Real


private theorem angular_distance_from_chord {θ θ₀ c : ℝ} (hc : 0 ≤ c)
    (hRange : |θ - θ₀| ≤ π)
    (hChord : (cos θ - cos θ₀)^2 + (sin θ - sin θ₀)^2 ≤ c^2) :
    |θ - θ₀| ≤ π * c / 2 := by
  have hCos := cos_le_one_sub_mul_cos_sq hRange
  have hπ := pi_pos
  have hSquare : (cos θ - cos θ₀)^2 + (sin θ - sin θ₀)^2 =
      2 - 2 * cos (θ - θ₀) := by
    rw [cos_sub]
    nlinarith only [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq θ₀]
  rw [hSquare] at hChord
  have hBound : 2 / π^2 * (θ - θ₀)^2 ≤ c^2 / 2 := by linarith
  have hMul := mul_le_mul_of_nonneg_right hBound (sq_nonneg π)
  have hp2 : π ^ 2 ≠ 0 := pow_ne_zero 2 hπ.ne'
  rw [show 2 / π ^ 2 * (θ - θ₀) ^ 2 * π ^ 2 = 2 * (θ - θ₀)^2 by field_simp] at hMul
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [hMul]

private theorem chord_near_polar_center_small_arcs {θ φ c : ℝ} (hc : 0 ≤ c)
    (hθ : θ ∈ Icc (-π) π) (hφ : φ ∈ Icc (-π) π)
    (hChord : (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ c^2) :
    let q := π * c / 2
    θ ∈ Icc (φ - q) (φ + q) ∪
      (Icc (φ - 2*π - q) (φ - 2*π + q) ∪ Icc (φ + 2*π - q) (φ + 2*π + q)) := by
  intro q
  rcases le_or_gt (θ-φ) π with hhi | hhi
  · rcases le_or_gt (-π) (θ-φ) with hlo | hlo
    · have hc' := angular_distance_from_chord hc (abs_le.mpr ⟨hlo,hhi⟩) hChord
      exact Or.inl ⟨by have := (abs_le.mp hc').1; dsimp [q]; linarith,
        by have := (abs_le.mp hc').2; dsimp [q]; linarith⟩
    · have hfr : |(θ + 2*π) - φ| ≤ π := abs_le.mpr
        ⟨by linarith only [hθ.1,hφ.2,pi_pos],by linarith only [hlo]⟩
      have hCh : (cos (θ+2*π) - cos φ)^2 + (sin (θ+2*π) - sin φ)^2 ≤ c^2 := by
        simpa using hChord
      have hDist := abs_le.mp (angular_distance_from_chord hc hfr hCh)
      exact Or.inr (Or.inl ⟨by dsimp [q]; linarith only [hDist.1],
        by dsimp [q]; linarith only [hDist.2]⟩)
  · have hfr : |(θ - 2*π) - φ| ≤ π := abs_le.mpr
      ⟨by linarith only [hhi],by linarith only [hθ.2,hφ.1,pi_pos]⟩
    have hCh : (cos (θ-2*π) - cos φ)^2 + (sin (θ-2*π) - sin φ)^2 ≤ c^2 := by
      simpa using hChord
    have hDist := abs_le.mp (angular_distance_from_chord hc hfr hCh)
    exact Or.inr (Or.inr ⟨by dsimp [q]; linarith only [hDist.1],
      by dsimp [q]; linarith only [hDist.2]⟩)



private theorem volume_chord_near_polar_center {φ c : ℝ} (hc : 0 ≤ c)
    (hφ : φ ∈ Icc (-π) π) :
    (volume : Measure ℝ) {θ | θ ∈ Icc (-π) π ∧
      (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ c^2} ≤ ENNReal.ofReal (3*π*c) := by
  let T := {θ | θ ∈ Icc (-π) π ∧
    (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ c^2}
  let q := π*c/2
  let A := Icc (φ-q) (φ+q)
  let B := Icc (φ-2*π-q) (φ-2*π+q)
  let C := Icc (φ+2*π-q) (φ+2*π+q)
  have hT : T ⊆ A ∪ (B ∪ C) := fun _ h => chord_near_polar_center_small_arcs hc h.1 hφ h.2
  have hAC : volume A = ENNReal.ofReal (π*c) := by
    dsimp [A,q]
    rw [Real.volume_Icc]
    congr 1
    ring
  have hBC : volume B = ENNReal.ofReal (π*c) := by
    dsimp [B,q]
    rw [Real.volume_Icc]
    congr 1
    ring
  have hCC : volume C = ENNReal.ofReal (π*c) := by
    dsimp [C,q]
    rw [Real.volume_Icc]
    congr 1
    ring
  calc
    volume T ≤ volume (A ∪ (B ∪ C)) := measure_mono hT
    _ ≤ volume A + volume (B ∪ C) := measure_union_le A (B ∪ C)
    _ ≤ volume A + (volume B + volume C) :=
      add_le_add_right (measure_union_le B C) (volume A)
    _ = ENNReal.ofReal (3*π*c) := by
      rw [hAC,hBC,hCC,← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring



private theorem chord_bound_from_polar_distance {r s a b θ φ : ℝ}
    (ha : 0 < a) (hr : a ≤ r) (hs : a ≤ s)
    (hdist : (r * cos θ - s * cos φ)^2 + (r * sin θ - s * sin φ)^2 ≤ b^2) :
    (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ (b / a)^2 := by
  let c := (cos θ - cos φ)^2 + (sin θ - sin φ)^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hIdentity : (r * cos θ - s * cos φ)^2 + (r * sin θ - s * sin φ)^2 =
      (r-s)^2 + r*s*c := by
    dsimp [c]
    linear_combination (r^2 - r*s) * (sin_sq_add_cos_sq θ) +
      (s^2 - r*s) * (sin_sq_add_cos_sq φ)
  rw [hIdentity] at hdist
  have ha2 : a^2 ≤ r*s := by
    rw [pow_two]
    exact mul_le_mul hr hs ha.le (ha.le.trans hr)
  have hcd := mul_le_mul_of_nonneg_right ha2 hc
  change c ≤ (b/a)^2
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos ha)]
  nlinarith only [hcd,hdist,sq_nonneg (r-s)]

private theorem polar_face_radius {H D cap r θ : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hCap : 0 < cap) (hr : 0 ≤ r)
    (hOutside : cap < r * (cos θ / √H - sin θ / √D)) :
    let a := H * D / (H + D)
    let q := cos θ / √H - sin θ / √D
    let rFace := cap / q
    0 < q ∧ cap * √a ≤ rFace ∧ rFace < r ∧ rFace * q = cap := by
  intro a q rFace
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : (√a / √H)^2 + (√a / √D)^2 = 1 := by
    rw [div_pow,div_pow,sq_sqrt ha.le,sq_sqrt hH.le,sq_sqrt hD.le]
    dsimp [a]
    field_simp
    ring
  have hQ : 0 < q := pos_of_mul_pos_right (hCap.trans hOutside) hr
  have hModel : √a * q ≤ 1 := by
    dsimp [q]
    have hTrig := sin_sq_add_cos_sq θ
    nlinarith only [hA,hTrig,sq_nonneg (cos θ - √a/√H),sq_nonneg (sin θ + √a/√D),
      show √a * (cos θ / √H - sin θ / √D) =
        cos θ * (√a/√H) - sin θ * (√a/√D) by ring]
  refine ⟨hQ, (le_div_iff₀ hQ).mpr ?_, (div_lt_iff₀ hQ).mpr hOutside, div_mul_cancel₀ _ hQ.ne'⟩
  convert mul_le_mul_of_nonneg_left hModel hCap.le using 1 <;> ring


private theorem measure_face_clipped_angles
    {H D d x₁ x₂ m t ε u₀ Rm φ : ℝ} {A : Set ℝ}
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < d)
    (hu₀ : 0 < u₀) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hCap : 0 < (x₂-x₁)/d) (hTrans : u₀ ≤ ((x₂-x₁)/d) * √(H*D/(H+D)))
    (hRm : u₀ ≤ Rm) (hφ : φ ∈ Icc (-π) π)
    (hm₁ : √H * ((m-x₁)/d) = Rm * cos φ)
    (hm₂ : √D * ((m-x₂)/d) = Rm * sin φ)
    (hClip : ∀ θ ∈ A, θ ∈ Icc (-π) π ∧ ∃ r ≥ 0,
      let n := cos θ/√H - sin θ/√D
      let s := ((x₂-x₁)/d)/n
      (x₂-x₁)/d < r*n ∧ |(x₁+d*(s*cos θ/√H)-m)/d| ≤ ε * t) :
    (volume : Measure ℝ) A ≤ ENNReal.ofReal (3*π*(√(H+D)*ε/u₀)*t) := by
  have hH0 := sqrt_pos.mpr hH
  have hD0 := sqrt_pos.mpr hD
  have hHD0 := sqrt_pos.mpr (add_pos hH hD)
  let b := √(H+D) * ε * t
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let K := {θ | θ ∈ Icc (-π) π ∧
    (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ (b/u₀)^2}
  have hSub : A ⊆ K := by
    intro θ hθ
    obtain ⟨hθI,r,hr,hrOut,hrGap⟩ := hClip θ hθ
    let n := cos θ/√H - sin θ/√D
    let s := ((x₂-x₁)/d)/n
    have h := polar_face_radius hH hD hCap hr hrOut
    change 0 < n ∧ (x₂-x₁)/d * √(H*D/(H+D)) ≤ s ∧ s < r ∧ s*n = (x₂-x₁)/d at h
    have hs₀ : u₀ ≤ s := hTrans.trans h.2.1
    let z := x₁+d*(s*cos θ/√H)
    have hz : z = x₂+d*(s*sin θ/√D) := by
      have h' := congrArg (fun v : ℝ => d*v) h.2.2.2
      have hEq : d * (s*n) = x₂-x₁ := by
        refine h'.trans ?_
        field_simp
      dsimp only [n] at hEq
      dsimp only [z]
      ring_nf at hEq ⊢
      linarith only [hEq]
    have hl : s*cos θ - Rm*cos φ = √H * ((z-m)/d) := by
      rw [←hm₁]
      dsimp [z]
      field_simp
      ring
    have hh : s*sin θ - Rm*sin φ = √D * ((z-m)/d) := by
      rw [←hm₂, hz]
      field_simp
      ring
    have hBound : ((z-m)/d)^2 ≤ (ε*t)^2 := by
      calc
        _ = |(z-m)/d|^2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hrGap 2
    have hEuclidean : (s*cos θ-Rm*cos φ)^2 + (s*sin θ-Rm*sin φ)^2 ≤ b^2 := by
      rw [hl,hh,mul_pow,mul_pow,sq_sqrt hH.le,sq_sqrt hD.le]
      rw [←add_mul,show b^2 = (H+D)*(ε*t)^2 by dsimp [b]; rw [mul_assoc,mul_pow,sq_sqrt (add_nonneg hH.le hD.le)]]
      exact mul_le_mul_of_nonneg_left hBound (add_nonneg hH.le hD.le)
    exact ⟨hθI, chord_bound_from_polar_distance hu₀ hs₀ hRm hEuclidean⟩
  refine (measure_mono hSub).trans ((volume_chord_near_polar_center (div_nonneg hb hu₀.le) hφ).trans_eq ?_)
  congr 1
  dsimp [b]
  ring


private theorem polar_coordinates_of_affine_face {H D X Y cap : ℝ} (hH : 0 < H)
    (hD : 0 < D) (hCap : 0 < cap) (hDiff : X-Y = cap) :
    let a := H*D/(H+D)
    ∃ r θ : ℝ, cap * √a ≤ r ∧ θ ∈ Icc (-π) π ∧
      √H*X = r*cos θ ∧ √D*Y = r*sin θ := by
  intro a
  let z : ℂ := ⟨√H*X,√D*Y⟩
  have hH' := sqrt_pos.mpr hH
  have hD' := sqrt_pos.mpr hD
  have hz : z ≠ 0 := by
    intro hz
    have hX : √H*X = 0 := congrArg Complex.re hz
    have hY : √D*Y = 0 := congrArg Complex.im hz
    have hX₀ := (mul_eq_zero.mp hX).resolve_left hH'.ne'
    have hY₀ := (mul_eq_zero.mp hY).resolve_left hD'.ne'
    linarith
  let r := ‖z‖
  let θ := z.arg
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hCos : √H*X = r*cos θ := by
    rw [show cos θ = (√H*X)/r from Complex.cos_arg hz]
    field_simp
  have hSin : √D*Y = r*sin θ := by
    rw [show sin θ = (√D*Y)/r from Complex.sin_arg z]
    field_simp
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : (√a / √H)^2 + (√a / √D)^2 = 1 := by
    rw [div_pow,div_pow,sq_sqrt ha.le,sq_sqrt hH.le,sq_sqrt hD.le]
    dsimp [a]
    field_simp
    ring
  have hC : √a * (cos θ / √H - sin θ / √D) ≤ 1 := by
    nlinarith only [hA,sin_sq_add_cos_sq θ,sq_nonneg (cos θ - √a/√H),
      sq_nonneg (sin θ + √a/√D),show √a*(cos θ/√H-sin θ/√D) =
        cos θ*(√a/√H)-sin θ*(√a/√D) by ring]
  have hExact : r * (cos θ / √H - sin θ / √D) = cap := by
    rw [mul_sub,← mul_div_assoc,← mul_div_assoc,←hCos,←hSin]
    rw [mul_comm (√H) X, mul_comm (√D) Y, mul_div_cancel_right₀ _ hH'.ne',
      mul_div_cancel_right₀ _ hD'.ne']
    exact hDiff
  have hRad : cap * √a ≤ r := by
    have h := mul_le_mul_of_nonneg_left hC hr.le
    rwa [show r*(√a*(cos θ/√H-sin θ/√D)) = (r*(cos θ/√H-sin θ/√D))*√a by ring,
      hExact,mul_one] at h
  exact ⟨r,θ,hRad,Ioc_subset_Icc_self (Complex.arg_mem_Ioc z),hCos,hSin⟩

private theorem discarded_ray_face_distance {F : ℝ → ℝ} {q m d t B J κ rFace r : ℝ}
    (hT : 0 < t) (hκ : 0 < κ) (hBJ : 0 ≤ B + J)
    (hMonotone : MonotoneOn F (Icc rFace r)) (hFace : rFace ≤ r)
    (hGap : κ * ((q - m) / d)^2 ≤ F rFace + J * t^2)
    (hLevel : F r ≤ B * t^2) :
    |(q - m) / d| ≤ √((B + J) / κ) * t := by
  have hF := hMonotone (left_mem_Icc.mpr hFace) (right_mem_Icc.mpr hFace) hFace
  have hLe : ((q - m) / d)^2 ≤ ((B + J) / κ) * t^2 := by
    rw [show (B + J) / κ * t^2 = ((B + J) * t^2) / κ by ring, le_div_iff₀ hκ]
    nlinarith only [hGap, hLevel, hF]
  apply le_of_sq_le_sq _ (by positivity)
  rwa [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hBJ hκ.le)]


private theorem measure_angles_of_discarded_band
    {H D d x₁ x₂ m t B J κ rMin rMax : ℝ} {A : Set ℝ}
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < d)
    (hMin : 0 < rMin) (hκ : 0 < κ) (hBJ : 0 ≤ B + J) (ht : 0 < t)
    (hCap : 0 < (x₂-x₁)/d) (hTrans : rMin ≤ ((x₂-x₁)/d) * √(H*D/(H+D)))
    (f : ℝ → ℝ → ℝ → ℝ)
    (hMono : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, MonotoneOn (f θ u) (Icc rMin rMax))
    (hFace : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc rMin rMax,
      s*(cos θ/√H - sin θ/√D) = (x₂-x₁)/d →
      κ * ((x₁+d*(s*cos θ/√H)-m)/d)^2 ≤ f θ u s + J*t^2)
    (hOutside : ∀ θ ∈ A, θ ∈ Icc (-π) π ∧ ∃ u ∈ Icc (0:ℝ) 1, ∃ r ∈ Icc rMin rMax,
      (x₂-x₁)/d < r*(cos θ/√H - sin θ/√D) ∧ f θ u r ≤ B*t^2) :
    (volume : Measure ℝ) A ≤ ENNReal.ofReal
      (3*π*(√(H+D)*√((B+J)/κ)/rMin)*t) := by
  have hDist : (m-x₁)/d - (m-x₂)/d = (x₂-x₁)/d := by ring
  obtain ⟨Rm,φ,hRm,hφ,hm₁,hm₂⟩ := polar_coordinates_of_affine_face hH hD hCap hDist
  refine measure_face_clipped_angles hH hD hd hMin (sqrt_nonneg _) ht.le hCap
    hTrans (hTrans.trans hRm) hφ hm₁ hm₂ ?_
  intro θ hθ
  obtain ⟨hθI,u,hu,r,hr,hOut,hLevel⟩ := hOutside θ hθ
  have hr₀ : 0 ≤ r := hMin.le.trans hr.1
  obtain ⟨_,hS,hsr,heq⟩ := polar_face_radius hH hD hCap hr₀ hOut
  let s := ((x₂-x₁)/d)/(cos θ/√H - sin θ/√D)
  have hsI : s ∈ Icc rMin rMax := ⟨hTrans.trans hS, hsr.le.trans hr.2⟩
  have hMono' : MonotoneOn (f θ u) (Icc s r) :=
    (hMono θ hθI u hu).mono (Icc_subset_Icc hsI.1 hr.2)
  refine ⟨hθI,r,hr₀,hOut,?_⟩
  exact discarded_ray_face_distance ht hκ hBJ hMono' hsr.le (hFace θ hθI u hu s hsI heq) hLevel


private theorem integrate_error_with_exception {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g f : X → ℝ} {S : Set X} {ε M : ℝ}
    (hS : MeasurableSet S) (hg : Integrable g μ) (hf : Integrable f μ)
    (hbound : ∀ᵐ x ∂μ, |g x-f x| ≤ ε + S.indicator (fun _ => M) x) :
    |(∫ x, g x ∂μ) - (∫ x, f x ∂μ)| ≤ ε*μ.real univ + M*μ.real S := by
  rw [← integral_sub hg hf]
  have hi : Integrable (S.indicator (fun _ => M)) μ := (integrable_const M).indicator hS
  calc
    _ ≤ ∫ x, |g x - f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ε + S.indicator (fun _ => M) x ∂μ :=
      integral_mono_ae (hg.sub hf).abs ((integrable_const ε).add hi) hbound
    _ = _ := by
      rw [integral_add (integrable_const ε) hi,MeasureTheory.integral_indicator hS,MeasureTheory.integral_const, setIntegral_const,
        smul_eq_mul,smul_eq_mul,mul_comm (μ.real univ),mul_comm (μ.real S)]


private theorem integrate_angular_exception {g f : ℝ × ℝ → ℝ}
    {B : Set ℝ} {ε M b : ℝ}
    (hB : MeasurableSet B) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hLength : (volume : Measure ℝ) B ≤ ENNReal.ofReal b) :
    let angles := Ioo (-Real.pi) Real.pi
    let samples := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict samples
    Integrable g (μ.prod ν) → Integrable f (μ.prod ν) →
    (∀ z ∈ angles ×ˢ samples,
      |g z-f z| ≤ ε + (B ×ˢ (univ : Set ℝ)).indicator (fun _ => M) z) →
    |(∫ z, g z ∂μ.prod ν) - (∫ z, f z ∂μ.prod ν)| ≤ ε*(2*Real.pi) + M*b := by
  intro angles samples μ ν hg hf hBound
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self))
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hν : ν univ = 1 := by simp [ν, samples]
  have hνR : ν.real univ = 1 := by simp [Measure.real,hν]
  have hμ : μ.real univ = 2*Real.pi := by
    rw [Measure.real,show μ univ = volume angles by simp [μ]]
    dsimp [angles]
    rw [Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]
    ring
  have hAE : ∀ᵐ z ∂μ.prod ν, z ∈ angles ×ˢ samples :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Icc)).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ =>
        (ae_restrict_mem measurableSet_Icc).mono fun u hu => ⟨hθ,hu⟩)
  have h := integrate_error_with_exception (hB.prod MeasurableSet.univ) hg hf
    (hAE.mono hBound)
  have hProd (T : Set ℝ) : (μ.prod ν).real (T ×ˢ (univ : Set ℝ)) = μ.real T := by
    simp only [Measure.real, Measure.prod_prod, hν, mul_one]
  rw [← Set.univ_prod_univ, hProd, hProd, hμ] at h
  have hB' : μ.real B ≤ b := by
    have hμB : μ B ≤ volume B := Measure.le_iff.mp (Measure.restrict_le_self (s := angles)) B hB
    have hh := hμB.trans hLength
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal hb)
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hB' hM) _)



private theorem clipped_elliptic_band_quantitative
    {H D d x₁ x₂ m t B J κ rMin R lo hi b₁ b₂ slope₀ Wmax ε δ K : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < d)
    (hMin : 0 < rMin) (hκ : 0 < κ) (hBJ : 0 ≤ B + J) (ht : 0 < t)
    (hCap : 0 < (x₂-x₁)/d) (hTrans : rMin ≤ ((x₂-x₁)/d) * √(H*D/(H+D)))
    (hlo : lo ≤ hi) (hLoMin : rMin ≤ lo) (hHiMax : hi ≤ R)
    (hb : b₁ < b₂) (hUpper : b₂ ≤ B*t^2) (hs : 0 < slope₀) (hWmax : 0 ≤ Wmax)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (f f' weight : ℝ → ℝ → ℝ → ℝ) (model : ℝ → ℝ)
    (hMono : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, MonotoneOn (f θ u) (Icc rMin R))
    (hFace : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc rMin R,
      s*(cos θ/√H - sin θ/√D) = (x₂-x₁)/d →
      κ * ((x₁+d*(s*cos θ/√H)-m)/d)^2 ≤ f θ u s + J*t^2) :
    let angles := Ioo (-π) π
    let samples := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict samples
    let band (θ u : ℝ) := {r | r ∈ Icc lo hi ∧ b₁ ≤ f θ u r ∧ f θ u r < b₂}
    let clip (θ : ℝ) := {r | r*(cos θ/√H - sin θ/√D) ≤ (x₂-x₁)/d}
    let mass (z : ℝ × ℝ) :=
      (∫ r in band z.1 z.2 ∩ clip z.1, weight z.1 z.2 r) / (b₂-b₁)
    let density (z : ℝ × ℝ) := model z.1/slope₀
    Integrable mass (μ.prod ν) → Integrable density (μ.prod ν) →
    (∀ z ∈ angles ×ˢ samples,
      f z.1 z.2 lo < b₁ ∧ b₂ < f z.1 z.2 hi ∧ |model z.1| ≤ K ∧
      (∀ r ∈ Icc lo hi, HasDerivAt (f z.1 z.2) (f' z.1 z.2 r) r) ∧
      (∀ r ∈ Ioo lo hi, slope₀/2 ≤ f' z.1 z.2 r ∧ |f' z.1 z.2 r-slope₀| ≤ δ) ∧
      ContinuousOn (weight z.1 z.2) (Icc lo hi) ∧
      ∀ r ∈ Icc lo hi, |weight z.1 z.2 r| ≤ Wmax ∧ |weight z.1 z.2 r-model z.1| ≤ ε) →
    |(∫ z, mass z ∂μ.prod ν) - (∫ z, density z ∂μ.prod ν)| ≤
      ((2/slope₀)*ε + (2*K/slope₀^2)*δ)*(2*π) +
      ((2*Wmax+K)/slope₀)*(3*π*(√(H+D)*√((B+J)/κ)/rMin)*t) := by
  intro angles samples μ ν band clip mass density hMass hDensity hData
  let A := {θ ∈ angles | ∃ u ∈ samples, ∃ r ∈ band θ u, r ∉ clip θ}
  let E := toMeasurable (volume : Measure ℝ) A
  let L := 3*π*(√(H+D)*√((B+J)/κ)/rMin)*t
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLength : (volume : Measure ℝ) E ≤ ENNReal.ofReal L := by
    rw [measure_toMeasurable]
    apply measure_angles_of_discarded_band hH hD hd hMin hκ hBJ ht hCap hTrans f hMono hFace
    rintro θ ⟨hθ, u, hu, r, hr, hOut⟩
    refine ⟨Ioo_subset_Icc_self hθ,u,hu,r,⟨hLoMin.trans hr.1.1,hr.1.2.trans hHiMax⟩,lt_of_not_ge hOut,hr.2.2.le.trans hUpper⟩
  apply integrate_angular_exception (measurableSet_toMeasurable _ _) hL (by positivity) hLength hMass hDensity
  intro z hz
  obtain ⟨hStart,hEnd,hModel,hDiff,hSlope,hCont,hWeight⟩ := hData z hz
  have hAbs : |model z.1/slope₀| ≤ K/slope₀ := by rw [abs_div,abs_of_pos hs]; gcongr
  let v := cos z.1/√H - sin z.1/√D
  let p := (x₂-x₁)/d
  have hp : 0 < p := hCap
  let S := if 0 < v then p/v else hi
  have hSet : band z.1 z.2 ∩ clip z.1 = band z.1 z.2 ∩ Iic S := by
    ext r
    change (_ ∧ r*v ≤ p) ↔ (_ ∧ r ≤ S)
    apply and_congr_right
    intro hr
    by_cases hv : 0 < v
    · simp only [S,ite_eq_left hv,le_div_iff₀ hv]
    · have hr₀ : 0 ≤ r := hMin.le.trans (hLoMin.trans hr.1.1)
      have hTrue : r*v ≤ p := (mul_nonpos_of_nonneg_of_nonpos hr₀ (le_of_not_gt hv)).trans hp.le
      simp [S,hv,hTrue,hr.1.2]
  have hComp := clipped_interval_band_weight_error hlo hb hStart hEnd hs hWmax hDiff hSlope hCont hWeight (S := S)
  change (|∫ r in band z.1 z.2 ∩ Iic S, weight z.1 z.2 r|/(b₂-b₁) ≤ 2*Wmax/slope₀) ∧
      (band z.1 z.2 ⊆ Iic S →
        |(∫ r in band z.1 z.2 ∩ Iic S, weight z.1 z.2 r)/(b₂-b₁) - model z.1/slope₀| ≤
          (2/slope₀)*ε + (2*|model z.1|/slope₀^2)*δ) at hComp
  by_cases hZE : z.1 ∈ E
  · rw [indicator_of_mem (show z ∈ E ×ˢ (univ : Set ℝ) from ⟨hZE,trivial⟩)]
    have hm : |mass z| ≤ 2*Wmax/slope₀ := by
      dsimp [mass]
      rw [hSet,abs_div,abs_of_pos (sub_pos.mpr hb)]
      exact hComp.1
    have h0 : 0 ≤ (2/slope₀)*ε + (2*K/slope₀^2)*δ := by positivity
    have hAll := (abs_sub _ _).trans (add_le_add hm hAbs)
    change |mass z - model z.1/slope₀| ≤ _
    rw [← add_div] at hAll
    exact hAll.trans (le_add_of_nonneg_left h0)
  · rw [indicator_of_notMem (show z ∉ E ×ˢ (univ : Set ℝ) from fun h => hZE h.1),add_zero]
    have hFull : band z.1 z.2 ⊆ clip z.1 := by
      intro r hr
      by_contra! hout
      exact hZE (subset_toMeasurable _ _ ⟨hz.1,z.2,hz.2,r,hr,hout⟩)
    have hS : band z.1 z.2 ⊆ Iic S := fun r hr =>
      (show r ∈ band z.1 z.2 ∩ Iic S from hSet ▸ ⟨hr,hFull hr⟩).2
    change |(∫ r in band z.1 z.2 ∩ clip z.1, weight z.1 z.2 r)/(b₂-b₁) - model z.1/slope₀| ≤ _
    rw [hSet]
    apply (hComp.2 hS).trans
    gcongr


open Real Set

open private radial_shell_quadratic_bracket from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell

private theorem uniform_quadratic_band_bracket {Z : Type*} (f : Z → ℝ → ℝ)
    {a R e U b₁ b₂ : ℝ} (hR : 0 ≤ R) (he : 0 < e) (hU : 0 ≤ U)
    (hPositive : 0 < a - (2*U+1)*e) (hFit : a+(2*U+1)*e ≤ R^2)
    (hb : b₁ < b₂) (hb₁ : |b₁-a| ≤ U*e) (hb₂ : |b₂-a| ≤ U*e)
    (hData : ∀ z r, r ∈ Icc 0 R → |f z r-r^2| ≤ U*e) :
    let error := max |b₁-a| |b₂-a| + U*e + e
    let lo := √(a-error)
    let hi := √(a+error)
    lo ≤ hi ∧ Icc lo hi ⊆ Icc 0 R ∧
    (∀ r ∈ Icc lo hi, |r^2-a| ≤ (2*U+1)*e ∧ |r-√a| ≤ ((2*U+1)/√a)*e) ∧
    ∀ z, f z lo < b₁ ∧ b₂ < f z hi ∧
      {r | r ∈ Icc 0 R ∧ b₁ ≤ f z r ∧ f z r < b₂} =
      {r | r ∈ Icc lo hi ∧ b₁ ≤ f z r ∧ f z r < b₂} := by
  intro error lo hi
  have hUpper : error ≤ (2*U+1)*e := by
    dsimp [error]
    linarith only [max_le hb₁ hb₂]
  have hNonneg : 0 ≤ error := by
    dsimp [error]
    exact add_nonneg (add_nonneg ((abs_nonneg _).trans (le_max_left ..)) (mul_nonneg hU he.le)) he.le
  have hPos : 0 < a-error := by linarith only [hPositive,hUpper]
  have ha : 0 < a := by linarith only [hPos,hNonneg]
  have hMax : a+error ≤ R^2 := by linarith only [hFit,hUpper]
  have hloSq : lo^2 = a-error := sq_sqrt hPos.le
  have hhiSq : hi^2 = a+error := sq_sqrt (add_nonneg ha.le hNonneg)
  have hlo : 0 ≤ lo := sqrt_nonneg _
  have hLoHi : lo ≤ hi := sqrt_le_sqrt (by linarith only [hNonneg])
  refine ⟨hLoHi,Icc_subset_Icc hlo (le_of_sq_le_sq (hhiSq.trans_le hMax) hR),?_,?_⟩
  · intro r hr
    have hrPos := hlo.trans hr.1
    have hLow := pow_le_pow_left₀ hlo hr.1 2
    have hHigh := pow_le_pow_left₀ hrPos hr.2 2
    rw [hloSq] at hLow
    rw [hhiSq] at hHigh
    have hSq : |r^2-a| ≤ (2*U+1)*e := abs_le.mpr
      ⟨by linarith only [hLow,hUpper],by linarith only [hHigh,hUpper]⟩
    refine ⟨hSq,?_⟩
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sqrt_pos.mpr ha)).mpr
    calc
      |r-√a| * √a ≤ |r-√a| * (r+√a) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hrPos) (abs_nonneg _)
      _ = |r^2-a| := by
        rw [←abs_of_nonneg (add_nonneg hrPos (sqrt_nonneg a)),←abs_mul]
        rw [show (r-√a)*(r+√a)=r^2-a by nlinarith only [sq_sqrt ha.le]]
      _ ≤ _ := hSq
  · intro z
    exact (radial_shell_quadratic_bracket hR hb.le (mul_nonneg hU he.le) he
      (hData z) hPos hMax).2



private theorem elliptic_band_rate_from_uniform_data
    {H D d x₁ x₂ m t U e J B κ R b₁ b₂ p Wmax K : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < d)
    (ht : 0 < t) (hte : t ≤ e) (hκ : 0 < κ) (hBJ : 0 ≤ B+J)
    (hCap : 1/2 ≤ (x₂-x₁)/d) (hU : 0 ≤ U) (hK : 0 ≤ K) (hWmax : 0 ≤ Wmax)
    (hb : b₁ < b₂) (hUpper : b₂-p ≤ B*t^2)
    (f f' weight : ℝ × ℝ → ℝ → ℝ) (model : ℝ → ℝ) :
    let a := H*D/(H+D)
    let r₀ := √a
    let angles := Ioo (-π) π
    let samples := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict samples
    let shell (z : ℝ × ℝ) := {r | r ∈ Icc 0 R ∧ b₁ ≤ f z r ∧ f z r < b₂} ∩
      {r | r*(cos z.1/√H-sin z.1/√D) ≤ (x₂-x₁)/d}
    let mass (z : ℝ × ℝ) := (∫ r in shell z, weight z r)/(b₂-b₁)
    let density (z : ℝ × ℝ) := model z.1*a/(2*r₀)
    √a < R → (2*U+1)*e ≤ a/4 → U*e ≤ r₀/2 → a+(2*U+1)*e ≤ R^2 →
    |b₁-a| ≤ U*e → |b₂-a| ≤ U*e →
    Integrable mass (μ.prod ν) → Integrable density (μ.prod ν) →
    (∀ z ∈ Icc (-π) π ×ˢ samples,
      |model z.1| ≤ K ∧ ContinuousOn (weight z) (Icc 0 R) ∧
      (∀ r ∈ Icc 0 R, |f z r-r^2| ≤ U*e ∧ HasDerivAt (f z) (f' z r) r ∧
        |f' z r-2*r| ≤ U*e ∧ |weight z r-model z.1*r^2| ≤ U*e ∧ |weight z r| ≤ Wmax) ∧
      ∀ s ∈ Icc (r₀/2) R, s*(cos z.1/√H-sin z.1/√D) = (x₂-x₁)/d →
        κ*((x₁+d*(s*cos z.1/√H)-m)/d)^2 ≤ f z s - p + J*t^2) →
    |(∫ z, mass z ∂μ.prod ν) - (∫ z, density z ∂μ.prod ν)| ≤
      (((2/(2*r₀))*(U+K*(2*U+1)) +
        (2*(K*a)/(2*r₀)^2)*(U+2*((2*U+1)/r₀)))*(2*π) +
        ((2*Wmax+K*a)/(2*r₀))*(3*π*(√(H+D)*√((B+J)/κ)/(r₀/2))))*e := by
  intro a r₀ angles samples μ ν shell mass density hR hSmall hSlopeSmall hFit hb₁ hb₂ hMass hDensity hData
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₀ : 0 < r₀ := sqrt_pos.mpr ha
  have hR₀ : 0 ≤ R := hr₀.le.trans hR.le
  have he := ht.trans_le hte
  have hPositive : 0 < a-(2*U+1)*e := by linarith only [ha,hSmall]
  let Z := {z : ℝ × ℝ // z ∈ Icc (-π) π ×ˢ samples}
  let err := max |b₁-a| |b₂-a| + U*e + e
  let lo := √(a-err)
  let hi := √(a+err)
  have hErr : err ≤ (2*U+1)*e := by dsimp [err]; linarith only [max_le hb₁ hb₂]
  have hBracket := uniform_quadratic_band_bracket (fun z : Z => f z.1)
    hR₀ he hU hPositive hFit hb hb₁ hb₂ (fun z r hr => ((hData z.1 z.2).2.2.1 r hr).1)
  obtain ⟨hLoHi,hSub,hRad,hCover⟩ := hBracket
  have hLo : 3*r₀/4 ≤ lo := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [show lo^2 = a-err from sq_sqrt (by linarith only [ha,hSmall,hErr])]
    have hSq : r₀^2 = a := sq_sqrt ha.le
    nlinarith only [hSq,hSmall,hErr,ha]
  have hL : r₀/2 ≤ lo := (by linarith only [hr₀] : r₀/2 ≤ 3*r₀/4).trans hLo
  have hHi : hi ≤ R := (hSub (right_mem_Icc.mpr hLoHi)).2
  have hCapPos : 0 < (x₂-x₁)/d := (by norm_num : (0:ℝ) < 1/2).trans_le hCap
  have hCapLow : r₀/2 ≤ ((x₂-x₁)/d)*√(H*D/(H+D)) := by
    change r₀/2 ≤ ((x₂-x₁)/d)*r₀
    linarith only [mul_le_mul_of_nonneg_right hCap hr₀.le]
  let g (θ u r : ℝ) := f (θ,u) r-p
  let ε := (U+K*(2*U+1))*e
  let δ := (U+2*((2*U+1)/r₀))*e
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hCompare := clipped_elliptic_band_quantitative hH hD hd (half_pos hr₀) hκ hBJ ht
    hCapPos hCapLow hLoHi hL hHi (show b₁-p < b₂-p by linarith only [hb])
    hUpper (show 0 < 2*r₀ by positivity) hWmax hε hδ (mul_nonneg hK ha.le)
    (m := m) (f := g) (f' := fun θ u r => f' (θ,u) r) (weight := fun θ u r => weight (θ,u) r)
    (model := fun θ => model θ*a)
  have hMono : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, MonotoneOn (g θ u) (Icc (r₀/2) R) := by
    intro θ hθ u hu
    apply (strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ ?_).monotoneOn
    · intro r hr
      have h := ((hData (θ,u) ⟨hθ,hu⟩).2.2.1 r ⟨(half_pos hr₀).le.trans hr.1,hr.2⟩).2.1
      exact (h.sub_const p).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro r hr
    have h := ((hData (θ,u) ⟨hθ,hu⟩).2.2.1 r ⟨(half_pos hr₀).le.trans hr.1.le,hr.2.le⟩).2
    rw [(h.1.sub_const p).deriv]
    linarith only [hr.1,hSlopeSmall,(abs_le.mp h.2.1).1,hr₀]
  have hDiv : b₂-p-(b₁-p) = b₂-b₁ := by ring
  have hBand (z : ℝ × ℝ) (hz : z ∈ angles ×ˢ samples) :
      {r | r ∈ Icc lo hi ∧ b₁-p ≤ g z.1 z.2 r ∧ g z.1 z.2 r < b₂-p} =
      {r | r ∈ Icc 0 R ∧ b₁ ≤ f z r ∧ f z r < b₂} := by
    obtain ⟨_,_,heq⟩ := hCover ⟨z,⟨Ioo_subset_Icc_self hz.1,hz.2⟩⟩
    rw [heq]
    ext r
    change (_ ∧ b₁-p ≤ f z r-p ∧ f z r-p < b₂-p) ↔ _
    simp only [sub_le_sub_iff_right,sub_lt_sub_iff_right]
    rfl
  let mass' (z : ℝ × ℝ) :=
    (∫ r in {r | r ∈ Icc lo hi ∧ b₁-p ≤ g z.1 z.2 r ∧ g z.1 z.2 r < b₂-p} ∩
      {r | r*(cos z.1/√H-sin z.1/√D) ≤ (x₂-x₁)/d}, weight z r)/(b₂-p-(b₁-p))
  have hAE : ∀ᵐ z ∂μ.prod ν, z ∈ angles ×ˢ samples :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Icc)).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ =>
        (ae_restrict_mem measurableSet_Icc).mono fun u hu => ⟨hθ,hu⟩)
  have hSame : mass' =ᵐ[μ.prod ν] mass := by
    filter_upwards [hAE] with z hz
    dsimp only [mass',mass,shell]
    rw [hBand z hz,hDiv]
  have hFace' : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (r₀/2) R,
      s*(cos θ/√H-sin θ/√D) = (x₂-x₁)/d →
      κ*((x₁+d*(s*cos θ/√H)-m)/d)^2 ≤ g θ u s+J*t^2 :=
    fun θ hθ u hu => (hData (θ,u) ⟨hθ,hu⟩).2.2.2
  have h := hCompare hMono hFace' (hMass.congr hSame.symm) hDensity ?_
  · change |(∫ z, mass' z ∂μ.prod ν) - ∫ z, density z ∂μ.prod ν| ≤ _ at h
    rw [integral_congr_ae hSame] at h
    apply h.trans
    dsimp only [ε,δ]
    let A := ((2/(2*r₀))*(U+K*(2*U+1)) +
        (2*(K*a)/(2*r₀)^2)*(U+2*((2*U+1)/r₀)))*(2*π)
    let C := ((2*Wmax+K*a)/(2*r₀))*(3*π*(√(H+D)*√((B+J)/κ)/(r₀/2)))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ = A*e+C*t := by dsimp [A,C]; ring
      _ ≤ (A+C)*e := by rw [add_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_left hte hC) _
  · intro z hz
    have hz' : z ∈ Icc (-π) π ×ˢ samples := ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
    obtain ⟨hMod,hCont,hVal,_⟩ := hData z hz'
    obtain ⟨hStart,hEnd,_⟩ := hCover ⟨z,hz'⟩
    refine ⟨?_,?_,?_,?_,?_,hCont.mono hSub,?_⟩
    · dsimp [g]
      linarith only [hStart]
    · dsimp [g]
      linarith only [hEnd]
    · rw [abs_mul,abs_of_pos ha]
      exact mul_le_mul_of_nonneg_right hMod ha.le
    · intro r hr
      exact ((hVal r (hSub hr)).2.1.sub_const p)
    · intro r hr
      have hr' := Ioo_subset_Icc_self hr
      have h := (hVal r (hSub hr')).2.2.1
      have hR := (hRad r hr').2
      constructor
      · have hLow := hLo.trans hr.1.le
        linarith only [hLow,hSlopeSmall,(abs_le.mp h).1]
      · dsimp [δ]
        have hDouble : |2*(r-r₀)| ≤ 2*(((2*U+1)/r₀)*e) := by
          simpa only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] using
            (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ)≤2))
        rw [show f' z r-2*r₀ = (f' z r-2*r)+2*(r-r₀) by ring]
        exact ((abs_add_le ..).trans (add_le_add h hDouble)).trans_eq (by ring)
    · intro r hr
      have hW := (hVal r (hSub hr)).2.2.2
      refine ⟨hW.2,?_⟩
      rw [show weight z r - model z.1*a =
        (weight z r - model z.1*r^2) + model z.1*(r^2-a) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      exact (add_le_add hW.1
        (mul_le_mul hMod (hRad r hr).1 (abs_nonneg _) hK)).trans_eq (by dsimp [ε]; ring)



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000


private theorem scaled_plane_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (f : ℝ × ℝ → ℝ) :
    (∫ p, f p) = ∫ p : ℝ × ℝ, (u * v) * f (u * p.1, v * p.2) := by
  let A := (u • ContinuousLinearMap.id ℝ ℝ).prodMap (v • ContinuousLinearMap.id ℝ ℝ)
  have hApp (p : ℝ × ℝ) : A p = (u * p.1, v * p.2) := by rfl
  have hInj : Function.Injective A := by
    intro x y h
    rw [hApp, hApp] at h
    exact Prod.ext (mul_left_cancel₀ hu.ne' (congrArg Prod.fst h))
      (mul_left_cancel₀ hv.ne' (congrArg Prod.snd h))
  have hSurj : Function.Surjective A := by
    intro x
    refine ⟨(x.1 / u, x.2 / v), ?_⟩
    rw [hApp]
    apply Prod.ext
    · change u * (x.1 / u) = x.1
      field_simp [hu.ne']
    · change v * (x.2 / v) = x.2
      field_simp [hv.ne']
  have hDet : A.det = u * v := by
    change (LinearMap.prodMap (u • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (v • LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
    rw [LinearMap.det_prodMap]
    simp [smul_eq_mul]
  have hJac := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (ℝ × ℝ)) MeasurableSet.univ
      (fun x _ => (A.hasFDerivAt (x := x)).hasFDerivWithinAt) hInj.injOn f
  rw [image_univ, hSurj.range_eq, setIntegral_univ, setIntegral_univ, hDet,
    abs_of_pos (mul_pos hu hv)] at hJac
  rw [hJac]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [hApp]
  exact smul_eq_mul _ _

private theorem elliptic_polar_integral {H D : ℝ} (hH : 0 < H) (hD : 0 < D)
    (f : ℝ × ℝ → ℝ) :
    (∫ p, f p) =
      ∫ p in polarCoord.target, (p.1 / (√H * √D)) *
        f (p.1 * cos p.2 / √H, p.1 * sin p.2 / √D) := by
  let u := (√H)⁻¹
  let v := (√D)⁻¹
  have hu : 0 < u := inv_pos.mpr (sqrt_pos.mpr hH)
  have hv : 0 < v := inv_pos.mpr (sqrt_pos.mpr hD)
  rw [scaled_plane_integral hu hv f, ← integral_comp_polarCoord_symm]
  apply integral_congr_ae
  filter_upwards [] with p
  change p.1 * ((u * v) * f (u * (p.1 * cos p.2), v * (p.1 * sin p.2))) = _
  dsimp [u, v]
  rw [show p.1 / (√H * √D) = p.1 * ((√H)⁻¹ * (√D)⁻¹) by rw [div_eq_mul_inv, mul_inv]]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (p.1 * cos p.2), mul_comm (p.1 * sin p.2)]
  simp only [mul_assoc]


private theorem elliptic_polar_integral_on_radius {H D R : ℝ} (hH : 0 < H) (hD : 0 < D)
    (f : ℝ × ℝ → ℝ)
    (hSupport : ∀ p : ℝ × ℝ, R^2 < H * p.1^2 + D * p.2^2 → f p = 0)
    (hR : 0 ≤ R)
    (hInt : IntegrableOn (fun p : ℝ × ℝ =>
      (p.1 / (√H * √D)) * f (p.1 * cos p.2 / √H, p.1 * sin p.2 / √D)) (Icc 0 R ×ˢ Ioo (-π) π)) :
    (∫ p, f p) = ∫ θ in Ioo (-π) π, ∫ r in Icc 0 R,
      (r / (√H * √D)) * f (r * cos θ / √H, r * sin θ / √D) := by
  let F (p : ℝ × ℝ) := (p.1 / (√H * √D)) * f (p.1 * cos p.2 / √H, p.1 * sin p.2 / √D)
  have hSq (p : ℝ × ℝ) : H * (p.1 * cos p.2 / √H)^2 + D * (p.1 * sin p.2 / √D)^2 = p.1^2 := by
    rw [div_pow, div_pow, sq_sqrt hH.le, sq_sqrt hD.le]
    field_simp
    rw [cos_sq_add_sin_sq, mul_one]
  have hSupportF : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p ∉ Ioc 0 R ×ˢ Ioo (-π) π → F p = 0 := by
    intro p hp hq
    have hOutside : R < p.1 := lt_of_not_ge fun hp' => hq ⟨⟨hp.1, hp'⟩, hp.2⟩
    have h := hSupport (p.1 * cos p.2 / √H, p.1 * sin p.2 / √D)
      (by rw [hSq]; exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hR, abs_of_pos hp.1]))
    simp only [F, h, mul_zero]
  have hRad : (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, F p) =
      ∫ p in Ioc (0:ℝ) R ×ˢ Ioo (-π) π, F p := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo)
    · exact prod_mono (fun _ h => h.1) Subset.rfl
    · exact fun p hp => hSupportF p hp.1 hp.2
  rw [elliptic_polar_integral hH hD]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, F p) = _
  rw [hRad]
  simp only [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hEq : (volume : Measure ℝ).restrict (Ioc 0 R) = volume.restrict (Icc 0 R) :=
    restrict_Ioc_eq_restrict_Icc
  rw [hEq]
  exact integral_prod_symm F (by simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hInt)


private theorem elliptic_polar_unit_average {H D R : ℝ} (hH : 0 < H) (hD : 0 < D) (hR : 0 ≤ R)
    (f : (ℝ × ℝ) × ℝ → ℝ)
    (hSupport : ∀ p : ℝ × ℝ, ∀ u : ℝ, R^2 < H * p.1^2 + D * p.2^2 → f (p, u) = 0) :
    let μ := (volume : Measure ℝ).restrict (Ioo (-π) π)
    let ν := (volume : Measure ℝ).restrict (Icc 0 1)
    let ρ := (volume : Measure ℝ).restrict (Icc 0 R)
    let K (q : (ℝ × ℝ) × ℝ) :=
      (q.1.1 / (√H * √D)) * f ((q.1.1 * cos q.1.2 / √H, q.1.1 * sin q.1.2 / √D), q.2)
    Integrable f (volume.prod ν) → Integrable K ((ρ.prod μ).prod ν) →
    (∫ q, f q ∂volume.prod ν) = ∫ z, (∫ r, K ((r, z.1), z.2) ∂ρ) ∂μ.prod ν := by
  intro μ ν ρ K hInt hK
  let L (q : ℝ × (ℝ × ℝ)) := K ((q.1, q.2.1), q.2.2)
  have hP := measurePreserving_prodAssoc ρ μ ν
  have hL : Integrable L (ρ.prod (μ.prod ν)) := hP.symm.integrable_comp_of_integrable hK
  have hSlices := hL.integral_prod_right
  rw [integral_prod_symm f hInt, integral_prod_symm _ hSlices]
  apply integral_congr_ae
  filter_upwards [hK.prod_left_ae] with u hu
  have hIntegrable : IntegrableOn (fun p : ℝ × ℝ => K (p, u)) (Icc (0:ℝ) R ×ˢ Ioo (-π) π) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hu
  exact elliptic_polar_integral_on_radius hH hD (fun p => f (p, u))
    (fun p hp => hSupport p u hp) hR hIntegrable

private noncomputable def viaEllipse (H D r θ : ℝ) : ℝ × ℝ :=
  (r * cos θ / √H, r * sin θ / √D)

private theorem ellipse_value_via_ellipse {H D : ℝ} (hH : 0 < H) (hD : 0 < D)
    (r θ : ℝ) :
    H * (viaEllipse H D r θ).1^2 + D * (viaEllipse H D r θ).2^2 = r^2 := by
  dsimp [viaEllipse]
  rw [div_pow, div_pow, sq_sqrt hH.le, sq_sqrt hD.le]
  field_simp
  rw [cos_sq_add_sin_sq, mul_one]

private theorem planar_cutoff_shell_polar_identity
    {ι : Type*} {H D R : ℝ} (hH : 0 < H) (hD : 0 < D) (hR₀ : 0 ≤ R)
    {energy : ι → (ℝ × ℝ) × ℝ → ℝ} {w : ι → ℝ × ℝ → ℝ}
    {b₁ b₂ step cap : ι → ℝ} :
    let angles := Ioo (-π) π
    let units := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict units
    let P (z : ℝ × ℝ) (r : ℝ) := viaEllipse H D r z.1
    let radWeight (i : ι) (z : ℝ × ℝ) (r : ℝ) := (r / (√H * √D)) * w i (P z r)
    let Disk := {p : ℝ × ℝ | H * p.1^2 + D * p.2^2 ≤ R^2}
    let A (i : ι) := {q : (ℝ × ℝ) × ℝ |
      q.1 ∈ Disk ∧ q.1.1 - q.1.2 ≤ cap i ∧ b₁ i ≤ energy i q ∧ energy i q < b₂ i}
    let f (i : ι) := (A i).indicator (fun q => w i q.1)
    let angleCut (θ : ℝ) := cos θ / √H - sin θ / √D
    let shell (i : ι) (z : ℝ × ℝ) :=
      {r | r ∈ Icc 0 R ∧ b₁ i ≤ energy i (P z r, z.2) ∧ energy i (P z r, z.2) < b₂ i} ∩
        {r | r * angleCut z.1 ≤ cap i}
    let mass (i : ι) (z : ℝ × ℝ) := (∫ r in shell i z, radWeight i z r) / step i
    ∀ i, ContinuousOn (energy i) (Disk ×ˢ univ) → ContinuousOn (w i) Disk →
      Integrable (mass i) (μ.prod ν) ∧
      (∫ q, f i q ∂volume.prod ν) / step i = ∫ z, mass i z ∂μ.prod ν := by
  intro angles units μ ν P radWeight Disk A f angleCut shell mass
  classical
  let ρ := (volume : Measure ℝ).restrict (Icc 0 R)
  let L (i : ι) (q : (ℝ × ℝ) × ℝ) :=
    (q.1.1 / (√H * √D)) * f i (viaEllipse H D q.1.1 q.1.2, q.2)
  have hDisk : IsCompact Disk := by
    let B := max (R / √H) (R / √D)
    have hClosed : IsClosed Disk := isClosed_le (by fun_prop) continuous_const
    have hBound : Disk ⊆ Metric.closedBall (0 : ℝ × ℝ) B := by
      intro q hq
      have hQ : H * q.1^2 + D * q.2^2 ≤ R^2 := hq
      have hAbs (q : ℝ) (a : ℝ) (ha : 0 < a) (h : a * q^2 ≤ R^2) : |q| ≤ R / √a := by
        apply (le_div_iff₀ (sqrt_pos.mpr ha)).mpr
        apply le_of_sq_le_sq _ hR₀
        rw [mul_pow, sq_abs, sq_sqrt ha.le, mul_comm]
        exact h
      have hx := hAbs q.1 H hH (by nlinarith only [hQ, mul_nonneg hD.le (sq_nonneg q.2)])
      have hy := hAbs q.2 D hD (by nlinarith only [hQ, mul_nonneg hH.le (sq_nonneg q.1)])
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (hx.trans (le_max_left ..)) (hy.trans (le_max_right ..))
    exact (isCompact_closedBall (0 : ℝ × ℝ) B).of_isClosed_subset hClosed hBound
  let Ext (i : ι) := (Disk ×ˢ (univ : Set ℝ)).piecewise (energy i) (fun _ => 0)
  have hExt (i : ι) (q : (ℝ × ℝ) × ℝ) (hq : q.1 ∈ Disk) : Ext i q = energy i q :=
    piecewise_eq_of_mem _ _ _ ⟨hq, trivial⟩
  have hInt : ∀ i, ContinuousOn (energy i) (Disk ×ˢ univ) ∧ ContinuousOn (w i) Disk → Measurable (Ext i) ∧ Integrable (f i) (volume.prod ν) ∧
      Integrable (L i) ((ρ.prod μ).prod ν) := by
    intro i hi
    have hExtMeas : Measurable (Ext i) := hi.1.measurable_piecewise continuous_const.continuousOn
      (hDisk.measurableSet.prod MeasurableSet.univ)
    let Wext := Disk.piecewise (w i) (fun _ => 0)
    have hWextMeas : Measurable Wext :=
      hi.2.measurable_piecewise continuous_const.continuousOn hDisk.measurableSet
    have hWext (q : ℝ × ℝ) (hq : q ∈ Disk) : Wext q = w i q := piecewise_eq_of_mem _ _ _ hq
    have hAeq : A i = {q : (ℝ × ℝ) × ℝ |
      q.1 ∈ Disk ∧ q.1.1 - q.1.2 ≤ cap i ∧ b₁ i ≤ Ext i q ∧ Ext i q < b₂ i} := by
      ext q
      change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
      exact and_congr_right (fun hq => by rw [hExt i q hq])
    have hAmeas : MeasurableSet (A i) := by
      rw [hAeq]
      exact (measurable_fst hDisk.measurableSet).inter
        ((measurableSet_le (measurable_fst.fst.sub measurable_fst.snd) measurable_const).inter
          (hExtMeas measurableSet_Ico))
    have hfext : f i = (A i).indicator (fun q => Wext q.1) := by
      funext q
      by_cases hq : q ∈ A i
      · rw [show f i q = w i q.1 from indicator_of_mem hq _, indicator_of_mem hq, hWext q.1 hq.1]
      · simp [f, hq]
    have hMeasF : Measurable (f i) := by
      rw [hfext]
      exact (hWextMeas.comp measurable_fst).indicator hAmeas
    obtain ⟨M, hM⟩ := (hDisk.image_of_continuousOn hi.2.abs).bddAbove
    let C := max 0 M
    have hC : 0 ≤ C := le_max_left ..
    have hfBound (q : (ℝ × ℝ) × ℝ) : |f i q| ≤ C := by
      by_cases hq : q ∈ A i
      · rw [show f i q = w i q.1 from indicator_of_mem hq _]
        exact (hM ⟨q.1, hq.1, rfl⟩).trans (le_max_right ..)
      · simp [f, hq, hC]
    let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    let _ : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self))
    have hVolFin : (volume.prod ν) (Disk ×ˢ (univ : Set ℝ)) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hDisk.measure_lt_top.ne (measure_ne_top _ _)
    have hfInt : Integrable (f i) (volume.prod ν) := by
      apply ((integrableOn_const (C := C) hVolFin).integrable_indicator
        (hDisk.measurableSet.prod MeasurableSet.univ)).mono' hMeasF.aestronglyMeasurable
      filter_upwards [] with q
      rw [Real.norm_eq_abs]
      by_cases hq : q ∈ Disk ×ˢ (univ : Set ℝ)
      · simpa only [indicator_of_mem hq] using hfBound q
      · have hn : q ∉ A i := fun h => hq ⟨h.1, trivial⟩
        simp [f, hn, indicator_of_notMem hq]
    have hMeasL : Measurable (L i) := by unfold L viaEllipse; fun_prop
    refine ⟨hExtMeas, hfInt, ?_⟩
    apply (integrable_const (R / (√H * √D) * C)).mono' hMeasL.aestronglyMeasurable
    have hr := ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) R) measurableSet_Icc
    have hr' : ∀ᵐ z ∂ρ.prod μ, z.1 ∈ Icc (0:ℝ) R :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).mpr
        (hr.mono fun _ h => .of_forall fun _ => h)
    have hr'' : ∀ᵐ z ∂(ρ.prod μ).prod ν, z.1.1 ∈ Icc (0:ℝ) R :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst.fst measurableSet_Icc)).mpr
        (hr'.mono fun _ h => .of_forall fun _ => h)
    filter_upwards [hr''] with q hq
    rw [Real.norm_eq_abs]
    change |q.1.1 / (√H * √D) * f i _| ≤ R / (√H * √D) * C
    rw [abs_mul, abs_of_nonneg (div_nonneg hq.1 (by positivity))]
    exact mul_le_mul (div_le_div_of_nonneg_right hq.2 (by positivity)) (hfBound _) (abs_nonneg _) (by positivity)
  have hSupport (i : ι) (p : ℝ × ℝ) (u : ℝ) (hp : R^2 < H * p.1^2 + D * p.2^2) :
      f i (p, u) = 0 :=
    indicator_of_notMem (fun h => hp.not_ge h.1) _
  have hSection (i : ι) (hEnergy : Measurable (Ext i)) (z : ℝ × ℝ) :
      (∫ r, L i ((r, z.1), z.2) ∂ρ) = ∫ r in shell i z, radWeight i z r := by
    let S := {r : ℝ | b₁ i ≤ Ext i (P z r, z.2) ∧ Ext i (P z r, z.2) < b₂ i} ∩
      {r | r * angleCut z.1 ≤ cap i}
    have hClip (r : ℝ) :
        (P z r).1 - (P z r).2 = r * angleCut z.1 := by dsimp [P, viaEllipse, angleCut]; ring
    have hRadius (r : ℝ) (hr : r ∈ Icc 0 R) : P z r ∈ Disk := by
      change H * (viaEllipse H D r z.1).1^2 + D * (viaEllipse H D r z.1).2^2 ≤ R^2
      rw [ellipse_value_via_ellipse hH hD]
      exact pow_le_pow_left₀ hr.1 hr.2 _
    have hSet : shell i z = Icc 0 R ∩ S := by
      ext r
      simp only [shell, S, mem_inter_iff, mem_ofPred_eq]
      by_cases hr : r ∈ Icc 0 R
      · rw [hExt i (P z r, z.2) (hRadius r hr)]
        tauto
      · tauto
    have hGraph : Measurable (fun r : ℝ => (P z r, z.2)) := by unfold P viaEllipse; fun_prop
    have hFin : MeasurableSet S := (hEnergy.comp hGraph measurableSet_Ico).inter
      (measurableSet_le (measurable_id.mul_const _) measurable_const)
    rw [hSet, inter_comm, ← Measure.restrict_restrict hFin, ← integral_indicator hFin]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 R) measurableSet_Icc] with r hr
    have hTest : ((P z r, z.2) ∈ A i) ↔ r ∈ S := by
      change (P z r ∈ Disk ∧ (P z r).1 - (P z r).2 ≤ _ ∧ _ ≤ _ ∧ _ < _) ↔ r ∈ S
      rw [hClip]
      simp only [hRadius r hr, true_and, S, mem_inter_iff, mem_ofPred_eq, hExt i (P z r, z.2) (hRadius r hr)]
      tauto
    change (r / (√H * √D)) * f i (P z r, z.2) = S.indicator (radWeight i z) r
    by_cases h : r ∈ S
    · rw [indicator_of_mem h]
      change _ * (A i).indicator _ (P z r, z.2) = _
      rw [indicator_of_mem (hTest.mpr h)]
    · rw [indicator_of_notMem h]
      change _ * (A i).indicator _ (P z r, z.2) = _
      rw [indicator_of_notMem (fun hp => h (hTest.mp hp)), mul_zero]
  intro i hEnergy hWeight
  have hi := hInt i ⟨hEnergy,hWeight⟩
  let T (q : ℝ × ℝ × ℝ) := L i ((q.1, q.2.1), q.2.2)
  have hT : Integrable T (ρ.prod (μ.prod ν)) :=
    (measurePreserving_prodAssoc ρ μ ν).symm.integrable_comp_of_integrable hi.2.2
  refine ⟨?_,?_⟩
  · simpa only [T, mass, hSection i hi.1] using hT.integral_prod_right.div_const (step i)
  have hAvg : (∫ q, f i q ∂volume.prod ν) = ∫ z, (∫ r, L i ((r, z.1), z.2) ∂ρ) ∂μ.prod ν :=
    elliptic_polar_unit_average hH hD hR₀ (f i) (hSupport i) hi.2.1 hi.2.2
  rw [hAvg, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with z
  change (∫ r, L i ((r, z.1), z.2) ∂ρ) / step i = (∫ r in shell i z, radWeight i z r) / step i
  rw [hSection i hi.1 z]

theorem normalized_planar_cutoff_shell_tendsto
    {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    {H D G k Δ R K : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) (hk : 0 ≤ k)
    (hΔ : 0 < Δ) (hK : 0 ≤ K)
    {energy : ι → (ℝ × ℝ) × ℝ → ℝ} {derivative : ι → ℝ × ℝ → ℝ → ℝ}
    {w : ι → ℝ × ℝ → ℝ}
    {b₁ b₂ step err cap : ι → ℝ} :
    let a := H * D / (H + D)
    let angles := Ioo (-π) π
    let units := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict units
    let ρ := (volume : Measure ℝ).restrict (Icc 0 R)
    let P (z : ℝ × ℝ) (r : ℝ) := viaEllipse H D r z.1
    let radWeight (i : ι) (z : ℝ × ℝ) (r : ℝ) := (r / (√H * √D)) * w i (P z r)
    let modelWeight (θ r : ℝ) := 8 * D * k * r * |sin θ| / (√D * G) * (r / (√H * √D))
    let Disk := {p : ℝ × ℝ | H * p.1^2 + D * p.2^2 ≤ R^2}
    let A (i : ι) := {q : (ℝ × ℝ) × ℝ |
      q.1 ∈ Disk ∧ q.1.1 - q.1.2 ≤ cap i ∧ b₁ i ≤ energy i q ∧ energy i q < b₂ i}
    let f (i : ι) := (A i).indicator (fun q => w i q.1)
    let L (i : ι) (q : (ℝ × ℝ) × ℝ) :=
      (q.1.1 / (√H * √D)) * f i ((viaEllipse H D q.1.1 q.1.2), q.2)
    √a < R → Tendsto cap F (𝓝 1) →
    Tendsto b₁ F (𝓝 a) → Tendsto b₂ F (𝓝 a) → Tendsto step F (𝓝 0) → Tendsto err F (𝓝 0) →
    (∀ᶠ i in F, ContinuousOn (energy i) (Disk ×ˢ univ) ∧ ContinuousOn (w i) Disk) →
    (∀ᶠ i in F, 0 < step i ∧ 0 ≤ err i ∧ b₂ i - b₁ i = step i * Δ ∧
      ∀ z ∈ angles ×ˢ units, ContinuousOn (radWeight i z) (Icc 0 R) ∧
        ∀ r ∈ Icc 0 R,
          |energy i (P z r, z.2) - r^2| ≤ err i ∧
          HasDerivAt (fun r => energy i (P z r, z.2)) (derivative i z r) r ∧
          |derivative i z r - 2 * r| ≤ err i ∧
          |radWeight i z r - modelWeight z.1 r| ≤ err i ∧
          0 ≤ radWeight i z r ∧ radWeight i z r ≤ K) →
    Tendsto (fun i => (∫ q, f i q ∂volume.prod ν) / step i) F
      (𝓝 ((16 * k * √a / (G * √H)) * Δ)) := by
  intro a angles units μ ν _ρ P radWeight _modelWeight Disk _A f _L hR hc hb₁ hb₂ hs he hCont hData
  have hR₀ : 0 ≤ R := (sqrt_nonneg a).trans hR.le
  let angleCut (θ : ℝ) := cos θ / √H - sin θ / √D
  let shell (i : ι) (z : ℝ × ℝ) :=
    {r | r ∈ Icc 0 R ∧ b₁ i ≤ energy i (P z r, z.2) ∧ energy i (P z r, z.2) < b₂ i} ∩
      {r | r * angleCut z.1 ≤ cap i}
  let mass (i : ι) (z : ℝ × ℝ) := (∫ r in shell i z, radWeight i z r) / step i
  have hInt : ∀ᶠ i in F, Integrable (mass i) (μ.prod ν) ∧
      (∫ q, f i q ∂volume.prod ν) / step i = ∫ z, mass i z ∂μ.prod ν := by
    filter_upwards [hCont] with i hi
    exact planar_cutoff_shell_polar_identity hH hD hR₀ (energy := energy) (w := w)
      (b₁ := b₁) (b₂ := b₂) (step := step) (cap := cap) i hi.1 hi.2
  have hMeas := hInt.mono fun _ hi => hi.1.aestronglyMeasurable
  have hConv := normalized_elliptic_shell_tendsto hH hD hG hk hΔ hK
    (f := fun i z r => energy i (P z r, z.2)) (f' := derivative) (weight := radWeight)
    hR hc hb₁ hb₂ hs he hMeas hData
  exact hConv.congr' (hInt.mono fun _ hi => hi.2.symm)

/-- The error after division by the actual energy band width is linear in the chart error.
The face growth condition controls the contribution from ray segments excluded by the cap. -/
theorem normalized_planar_cutoff_shell_rate
    {H D G k R d x₁ x₂ m t e U J B κ b₁ b₂ p Wmax : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) (hk : 0 ≤ k) (hd : 0 < d)
    (ht : 0 < t) (hte : t ≤ e) (hκ : 0 < κ) (hBJ : 0 ≤ B+J)
    (hCap : 1/2 ≤ (x₂-x₁)/d) (hU : 0 ≤ U) (hWmax : 0 ≤ Wmax)
    (hb : b₁ < b₂) (hUpper : b₂-p ≤ B*t^2)
    (energy : (ℝ × ℝ) × ℝ → ℝ) (derivative : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    let a := H*D/(H+D)
    let r₀ := √a
    let samples := Icc (0:ℝ) 1
    let ν := (volume : Measure ℝ).restrict samples
    let P (z : ℝ × ℝ) (r : ℝ) := viaEllipse H D r z.1
    let f (z : ℝ × ℝ) (r : ℝ) := energy (P z r,z.2)
    let radWeight (z : ℝ × ℝ) (r : ℝ) := (r/(√H*√D))*w (P z r)
    let model (θ : ℝ) := 8*k*|sin θ|/(G*√H)
    let K := 8*k/(G*√H)
    let Disk := {q : ℝ × ℝ | H*q.1^2+D*q.2^2 ≤ R^2}
    let A := {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.1.1-q.1.2 ≤ (x₂-x₁)/d ∧
      b₁ ≤ energy q ∧ energy q < b₂}
    √a < R → (2*U+1)*e ≤ a/4 → U*e ≤ r₀/2 → a+(2*U+1)*e ≤ R^2 →
    |b₁-a| ≤ U*e → |b₂-a| ≤ U*e →
    ContinuousOn energy (Disk ×ˢ univ) → ContinuousOn w Disk →
    (∀ z ∈ Icc (-π) π ×ˢ samples,
      ContinuousOn (radWeight z) (Icc 0 R) ∧
      (∀ r ∈ Icc 0 R, |f z r-r^2| ≤ U*e ∧ HasDerivAt (f z) (derivative z r) r ∧
        |derivative z r-2*r| ≤ U*e ∧ |radWeight z r-model z.1*r^2| ≤ U*e ∧
        |radWeight z r| ≤ Wmax) ∧
      ∀ s ∈ Icc (r₀/2) R, s*(cos z.1/√H-sin z.1/√D) = (x₂-x₁)/d →
        κ*((x₁+d*(s*cos z.1/√H)-m)/d)^2 ≤ f z s - p + J*t^2) →
    |(∫ q, A.indicator (fun q => w q.1) q ∂volume.prod ν)/(b₂-b₁) - 16*k*r₀/(G*√H)| ≤
      (((2/(2*r₀))*(U+K*(2*U+1)) +
        (2*(K*a)/(2*r₀)^2)*(U+2*((2*U+1)/r₀)))*(2*π) +
        ((2*Wmax+K*a)/(2*r₀))*(3*π*(√(H+D)*√((B+J)/κ)/(r₀/2))))*e := by
  intro a r₀ samples ν P f radWeight model K Disk A hR hSmall hSlopeSmall hFit hb₁ hb₂ hE hW hData
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₀ : 0 < r₀ := sqrt_pos.mpr ha
  have hR₀ : 0 ≤ R := hr₀.le.trans hR.le
  let angles := Ioo (-π) π
  let μ := (volume : Measure ℝ).restrict angles
  let mass (z : ℝ × ℝ) :=
    (∫ r in {r | r ∈ Icc 0 R ∧ b₁ ≤ f z r ∧ f z r < b₂} ∩
      {r | r*(cos z.1/√H-sin z.1/√D) ≤ (x₂-x₁)/d}, radWeight z r)/(b₂-b₁)
  let density (z : ℝ × ℝ) := model z.1*a/(2*r₀)
  obtain ⟨hMass,hIdentity⟩ := planar_cutoff_shell_polar_identity hH hD hR₀
    (energy := fun (_ : Unit) => energy) (w := fun _ => w) (b₁ := fun _ => b₁)
    (b₂ := fun _ => b₂) (step := fun _ => b₂-b₁) (cap := fun _ => (x₂-x₁)/d) () hE hW
  change Integrable mass (μ.prod ν) at hMass
  change (∫ q, A.indicator (fun q => w q.1) q ∂volume.prod ν)/(b₂-b₁) =
    ∫ z, mass z ∂μ.prod ν at hIdentity
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self))
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hModel (θ : ℝ) : |model θ| ≤ K := by
    have hSin := abs_sin_le_one θ
    have hEq : model θ = K*|sin θ| := by dsimp [model,K]; ring
    rw [hEq,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hSin hK₀).trans_eq (mul_one _)
  have hInt : Integrable density (μ.prod ν) := by
    apply (integrable_const (K*a/(2*r₀))).mono'
      (show AEStronglyMeasurable density (μ.prod ν) by unfold density model; fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    dsimp [density]
    rw [abs_div,abs_mul,abs_of_pos ha,abs_of_pos (by positivity : 0 < 2*r₀)]
    gcongr
    exact hModel z.1
  have hRate := elliptic_band_rate_from_uniform_data hH hD hd ht hte hκ hBJ hCap hU hK₀ hWmax
    hb hUpper f derivative radWeight model hR hSmall hSlopeSmall hFit hb₁ hb₂ hMass hInt
    (fun z hz => ⟨hModel z.1,hData z hz⟩)
  have hDensity : (∫ z, density z ∂μ.prod ν) = 16*k*r₀/(G*√H) := by
    change (∫ z : ℝ × ℝ, model z.1*a/(2*r₀) ∂μ.prod ν) = _
    have hDens (z : ℝ × ℝ) :
        model z.1*a/(2*r₀) =
        (8*D*k*r₀*|sin z.1|/(√D*G)*(r₀/(√H*√D)))/(2*r₀) * (1:ℝ) := by
      dsimp [model]
      field_simp [hG.ne',(sqrt_pos.mpr hH).ne',(sqrt_pos.mpr hD).ne',hr₀.ne']
      rw [sq_sqrt hD.le,show r₀^2=a from sq_sqrt ha.le]
    simp_rw [hDens]
    let aux (θ : ℝ) := (8*D*k*r₀*|sin θ|/(√D*G)*(r₀/(√H*√D)))/(2*r₀)
    change (∫ z : ℝ × ℝ, aux z.1 * (fun _ : ℝ => (1:ℝ)) z.2 ∂μ.prod ν) = _
    rw [integral_prod_mul (μ := μ) (ν := ν) aux (fun _ : ℝ => (1:ℝ)),integral_const,smul_eq_mul]
    have hν : ν.real univ = 1 := by simp [ν,samples,measureReal_restrict_apply MeasurableSet.univ]
    rw [hν,one_mul,mul_one]
    change (∫ θ in angles, aux θ) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith only [pi_pos])]
    exact polar_cutoff_coefficient hH hD hG
  rw [hIdentity,← hDensity]
  exact hRate


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
