/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Convergence and domination of clipped weighted radial shells. -/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell

noncomputable section

open Set
open MeasureTheory
open Filter Topology
open Set MeasureTheory
open Set MeasureTheory Filter Topology

private theorem radial_shell_interval {f f' : ℝ → ℝ} {lo hi b₁ b₂ lower upper : ℝ}
    (hlo : lo ≤ hi) (hb : b₁ < b₂) (hStart : f lo < b₁) (hEnd : b₂ < f hi)
    (hLower : 0 < lower)
    (hDiff : ∀ r ∈ Icc lo hi, HasDerivAt f (f' r) r)
    (hSlope : ∀ r ∈ Ioo lo hi, lower ≤ f' r ∧ f' r ≤ upper) :
    ∃ r₁ r₂ : ℝ, r₁ ∈ Icc lo hi ∧ r₂ ∈ Icc lo hi ∧ f r₁ = b₁ ∧ f r₂ = b₂ ∧
      {r | r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂} = Ico r₁ r₂ ∧
      lower * (r₂ - r₁) ≤ b₂ - b₁ ∧ b₂ - b₁ ≤ upper * (r₂ - r₁) := by
  have hCont : ContinuousOn f (Icc lo hi) :=
    fun x hx => (hDiff x hx).continuousAt.continuousWithinAt
  have hMono := strictMonoOn_of_deriv_pos (convex_Icc lo hi) hCont (by
    rw [interior_Icc]
    intro x hx
    rw [(hDiff x (Ioo_subset_Icc_self hx)).deriv]
    exact hLower.trans_le (hSlope x hx).1)
  obtain ⟨r₁, hr₁, he₁⟩ := intermediate_value_Icc hlo hCont
    (show b₁ ∈ Icc (f lo) (f hi) from ⟨hStart.le, (hb.trans hEnd).le⟩)
  obtain ⟨r₂, hr₂, he₂⟩ := intermediate_value_Icc hlo hCont
    (show b₂ ∈ Icc (f lo) (f hi) from ⟨(hStart.trans hb).le, hEnd.le⟩)
  have hr : r₁ < r₂ := (hMono.lt_iff_lt hr₁ hr₂).mp (by rwa [he₁, he₂])
  have hSub : Icc r₁ r₂ ⊆ Icc lo hi := Icc_subset_Icc hr₁.1 hr₂.2
  have hSet : {r | r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂} = Ico r₁ r₂ := by
    ext x
    change x ∈ Icc lo hi ∧ b₁ ≤ f x ∧ f x < b₂ ↔ r₁ ≤ x ∧ x < r₂
    constructor
    · rintro ⟨hx, hl, hu⟩
      rw [← he₁] at hl
      rw [← he₂] at hu
      exact ⟨(hMono.le_iff_le hr₁ hx).mp hl, (hMono.lt_iff_lt hx hr₂).mp hu⟩
    · rintro ⟨hl, hu⟩
      have hx := hSub ⟨hl, hu.le⟩
      exact ⟨hx, he₁ ▸ hMono.monotoneOn hr₁ hx hl, he₂ ▸ hMono hx hr₂ hu⟩
  obtain ⟨r, hrBand, hrRate⟩ := exists_hasDerivAt_eq_slope f f' hr (hCont.mono hSub)
    (fun x hx => hDiff x (hSub (Ioo_subset_Icc_self hx)))
  have hrInterior : r ∈ Ioo lo hi := ⟨hr₁.1.trans_lt hrBand.1, hrBand.2.trans_le hr₂.2⟩
  obtain ⟨hL, hU⟩ := hSlope r hrInterior
  rw [hrRate, he₁, he₂] at hL hU
  exact ⟨r₁, r₂, hr₁, hr₂, he₁, he₂, hSet, (le_div_iff₀ (sub_pos.mpr hr)).mp hL,
    (div_le_iff₀ (sub_pos.mpr hr)).mp hU⟩



private theorem weighted_radial_shell_bounds {f f' weight : ℝ → ℝ}
    {lo hi b₁ b₂ lower upper leftWeight rightWeight : ℝ}
    (hlo : lo ≤ hi) (hb : b₁ < b₂) (hStart : f lo < b₁) (hEnd : b₂ < f hi)
    (hLower : 0 < lower) (hWeights : 0 ≤ leftWeight ∧ 0 ≤ rightWeight)
    (hDiff : ∀ r ∈ Icc lo hi, HasDerivAt f (f' r) r)
    (hSlope : ∀ r ∈ Ioo lo hi, lower ≤ f' r ∧ f' r ≤ upper)
    (hCont : ContinuousOn weight (Icc lo hi))
    (hWeight : ∀ r ∈ Icc lo hi, leftWeight ≤ weight r ∧ weight r ≤ rightWeight) :
    let shell := {r | r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂}
    leftWeight * ((b₂ - b₁) / upper) ≤ (∫ r in shell, weight r) ∧
      (∫ r in shell, weight r) ≤ rightWeight * ((b₂ - b₁) / lower) := by
  intro shell
  obtain ⟨r₁, r₂, hr₁, hr₂, he₁, he₂, hShell, hMat₁, hMat₂⟩ :=
    radial_shell_interval hlo hb hStart hEnd hLower hDiff hSlope
  have hF : StrictMonoOn f (Icc lo hi) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x hx => (hDiff x hx).continuousAt.continuousWithinAt) (by
        rw [interior_Icc]
        intro x hx
        rw [(hDiff x (Ioo_subset_Icc_self hx)).deriv]
        exact hLower.trans_le (hSlope x hx).1)
  have hr : r₁ < r₂ := (hF.lt_iff_lt hr₁ hr₂).mp (by rwa [he₁, he₂])
  have hUpper : 0 < upper := pos_of_mul_pos_left ((sub_pos.mpr hb).trans_le hMat₂) (sub_nonneg.mpr hr.le)
  have hSub : Icc r₁ r₂ ⊆ Icc lo hi := Icc_subset_Icc hr₁.1 hr₂.2
  have hI : IntervalIntegrable weight volume r₁ r₂ := (hCont.mono hSub).intervalIntegrable_of_Icc hr.le
  have hEqual : (∫ r in shell, weight r) = ∫ r in r₁..r₂, weight r := by
    rw [show shell = Ico r₁ r₂ from hShell, intervalIntegral.integral_of_le hr.le, integral_Ico_eq_integral_Ioc]
  have hStartI : (∫ _ in r₁..r₂, leftWeight) ≤ ∫ r in r₁..r₂, weight r := by
    apply intervalIntegral.integral_mono_on hr.le intervalIntegrable_const hI
    exact fun x hx => (hWeight x (hSub hx)).1
  have hEndI : (∫ r in r₁..r₂, weight r) ≤ ∫ _ in r₁..r₂, rightWeight := by
    apply intervalIntegral.integral_mono_on hr.le hI intervalIntegrable_const
    exact fun x hx => (hWeight x (hSub hx)).2
  rw [hEqual]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (r₂ - r₁)] at hStartI hEndI
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hUpper).mpr (by linarith only [hMat₂]))
      hWeights.1).trans hStartI
  · exact hEndI.trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hLower).mpr (by linarith only [hMat₁])) hWeights.2)



private theorem normalized_weighted_shell_tendsto {I : Type*} {F : Filter I}
    {f f' weight : I → ℝ → ℝ} {lo hi b₁ b₂ lower upper wl wu step : I → ℝ}
    {s₀ w₀ Δ : ℝ} (hs₀ : 0 < s₀) (hΔ : 0 < Δ)
    (hl : Tendsto lower F (𝓝 s₀)) (hu : Tendsto upper F (𝓝 s₀))
    (hwl : Tendsto wl F (𝓝 w₀)) (hwu : Tendsto wu F (𝓝 w₀))
    (hData : ∀ᶠ i in F,
      lo i ≤ hi i ∧ f i (lo i) < b₁ i ∧ b₂ i < f i (hi i) ∧
      0 < step i ∧ b₂ i - b₁ i = step i * Δ ∧
      0 ≤ wl i ∧ 0 ≤ wu i ∧
      (∀ r ∈ Icc (lo i) (hi i), HasDerivAt (f i) (f' i r) r) ∧
      (∀ r ∈ Ioo (lo i) (hi i), lower i ≤ f' i r ∧ f' i r ≤ upper i) ∧
      ContinuousOn (weight i) (Icc (lo i) (hi i)) ∧
      ∀ r ∈ Icc (lo i) (hi i), wl i ≤ weight i r ∧ weight i r ≤ wu i) :
    Tendsto (fun i =>
      (∫ r in {r | r ∈ Icc (lo i) (hi i) ∧ b₁ i ≤ f i r ∧ f i r < b₂ i}, weight i r) / step i)
      F (𝓝 (w₀ * (Δ / s₀))) := by
  have hLeft := hwl.mul ((tendsto_const_nhds (x := Δ)).div hu hs₀.ne')
  have hRight := hwu.mul ((tendsto_const_nhds (x := Δ)).div hl hs₀.ne')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLeft hRight
  · filter_upwards [hData, hl.eventually (Ioi_mem_nhds hs₀), hu.eventually (Ioi_mem_nhds hs₀)] with i h hl' hu'
    obtain ⟨hlo, hStart, hEnd, hStep, hEq, hwl, hwu, hDiff, hSlope, hCont, hWeight⟩ := h
    have hb : b₁ i < b₂ i := sub_pos.mp (hEq.symm ▸ mul_pos hStep hΔ)
    have hBound := (weighted_radial_shell_bounds hlo hb hStart hEnd hl' ⟨hwl, hwu⟩ hDiff hSlope hCont hWeight).1
    apply (le_div_iff₀ hStep).mpr
    rw [hEq] at hBound
    calc
      wl i * (Δ / upper i) * step i = wl i * (step i * Δ / upper i) := by ring
      _ ≤ _ := hBound
  · filter_upwards [hData, hl.eventually (Ioi_mem_nhds hs₀)] with i h hl'
    obtain ⟨hlo, hStart, hEnd, hStep, hEq, hwl, hwu, hDiff, hSlope, hCont, hWeight⟩ := h
    have hb : b₁ i < b₂ i := sub_pos.mp (hEq.symm ▸ mul_pos hStep hΔ)
    have hBound := (weighted_radial_shell_bounds hlo hb hStart hEnd hl' ⟨hwl, hwu⟩ hDiff hSlope hCont hWeight).2
    apply (div_le_iff₀ hStep).mpr
    rw [hEq] at hBound
    calc
      _ ≤ wu i * (step i * Δ / lower i) := hBound
      _ = wu i * (Δ / lower i) * step i := by ring

private theorem clipped_weighted_shell_le
    {f f' weight : ℝ → ℝ} {lo hi b₁ b₂ slope K : ℝ}
    (hslope : 0 < slope) (hcut : b₁ ≤ b₂) (hK : 0 ≤ K)
    (hDiff : ∀ r ∈ Icc lo hi, HasDerivAt f (f' r) r)
    (hSlope : ∀ r ∈ Ioo lo hi, slope ≤ f' r)
    (hWeight : ∀ r ∈ Icc lo hi, |weight r| ≤ K)
    {clip : Set ℝ}
    (hIntegrable : IntegrableOn weight {r | r ∈ Icc lo hi ∧ r ∈ clip ∧ b₁ ≤ f r ∧ f r < b₂}) :
    |∫ r in {r | r ∈ Icc lo hi ∧ r ∈ clip ∧ b₁ ≤ f r ∧ f r < b₂}, weight r| ≤
      K * ((b₂ - b₁) / slope) := by
  let A := {r | r ∈ Icc lo hi ∧ r ∈ clip ∧ b₁ ≤ f r ∧ f r < b₂}
  have hA : A ⊆ Icc lo hi := fun _ hp => hp.1
  have hCont : ContinuousOn f (Icc lo hi) :=
    fun r hr => (hDiff r hr).continuousAt.continuousWithinAt
  have hPair (x y : ℝ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≤ y) :
      y - x ≤ (b₂ - b₁) / slope := by
    apply (le_div_iff₀ hslope).mpr
    rcases hxy.eq_or_lt with heq | hlt
    · rw [heq, sub_self, zero_mul]
      exact sub_nonneg.mpr hcut
    have hSub : Icc x y ⊆ Icc lo hi := Icc_subset_Icc hx.1.1 hy.1.2
    obtain ⟨r, hr, hq⟩ := exists_hasDerivAt_eq_slope f f' hlt (hCont.mono hSub)
      (fun r hr => hDiff r (hSub (Ioo_subset_Icc_self hr)))
    have hD := hSlope r ⟨hx.1.1.trans_lt hr.1, hr.2.trans_le hy.1.2⟩
    rw [hq] at hD
    have hf := (le_div_iff₀ (sub_pos.mpr hlt)).mp hD
    exact (mul_comm ..).trans_le (hf.trans (sub_le_sub hy.2.2.2.le hx.2.2.1))
  have hDist (x y : ℝ) (hx : x ∈ A) (hy : y ∈ A) :
      dist x y ≤ (b₂ - b₁) / slope := by
    rcases le_total x y with hxy | hyx
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hPair x y hx hy hxy
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hPair y x hy hx hyx
  have hDiam : Metric.ediam A ≤ ENNReal.ofReal ((b₂ - b₁) / slope) :=
    Metric.ediam_le_of_forall_dist_le (fun x hx y hy => hDist x y hx hy)
  have hVol : volume.real A ≤ (b₂ - b₁) / slope := by
    have h := (Real.volume_le_diam A).trans hDiam
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hcut) hslope.le))
  have hFin : volume A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Real.volume_le_diam A).trans hDiam)
  let _ : IsFiniteMeasure (volume.restrict A) := MeasureTheory.isFiniteMeasure_restrict.mpr hFin
  have hDom : ∀ᵐ r ∂volume.restrict A, |weight r| ≤ K := by
    apply ae_restrict_of_ae_restrict_of_subset hA
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
    exact hWeight r hr
  change |∫ r in A, weight r| ≤ _
  calc
    _ ≤ ∫ r in A, |weight r| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in A, K := integral_mono_ae hIntegrable.abs (integrable_const K) hDom
    _ = volume.real A * K := by simp [smul_eq_mul]
    _ ≤ K * ((b₂ - b₁) / slope) := (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left hVol hK)



private theorem clipped_radial_integral_tendsto {I : Type*} {F : Filter I}
    {shell : I → Set ℝ} {weight : I → ℝ → ℝ} {step cap lo hi : I → ℝ}
    {v r₀ cap₀ mass : ℝ} (hBoundary : r₀ * v ≠ cap₀)
    (hlo : Tendsto lo F (𝓝 r₀)) (hhi : Tendsto hi F (𝓝 r₀))
    (hcap : Tendsto cap F (𝓝 cap₀))
    (hshell : ∀ᶠ i in F, shell i ⊆ Icc (lo i) (hi i))
    (hMass : Tendsto (fun i => (∫ r in shell i, weight i r) / step i) F (𝓝 mass)) :
    Tendsto (fun i => (∫ r in shell i ∩ {r | r * v ≤ cap i}, weight i r) / step i) F
      (𝓝 (if r₀ * v < cap₀ then mass else 0)) := by
  have hl := hlo.mul_const v
  have hh := hhi.mul_const v
  rcases lt_or_gt_of_ne hBoundary with hin | hout
  · rw [ite_eq_left hin]
    apply hMass.congr'
    filter_upwards [hshell, hl.eventually_lt hcap hin, hh.eventually_lt hcap hin] with i hsub ha hb
    have hContain : shell i ⊆ {r | r * v ≤ cap i} := by
      intro r hr
      obtain ⟨hrl, hru⟩ := hsub hr
      rcases le_total 0 v with hv | hv
      · exact (mul_le_mul_of_nonneg_right hru hv).trans hb.le
      · exact (mul_le_mul_of_nonpos_right hrl hv).trans ha.le
    rw [inter_eq_left.mpr hContain]
  · rw [ite_eq_right hout.not_gt]
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [hshell, hcap.eventually_lt hl hout, hcap.eventually_lt hh hout] with i hsub ha hb
    have hEmpty : shell i ∩ {r | r * v ≤ cap i} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro r ⟨hr, hclip⟩
      obtain ⟨hrl, hru⟩ := hsub hr
      rcases le_total 0 v with hv | hv
      · exact (ha.trans_le (mul_le_mul_of_nonneg_right hrl hv)).not_ge hclip
      · exact (hb.trans_le (mul_le_mul_of_nonpos_right hru hv)).not_ge hclip
    simp [hEmpty]


private theorem radial_shell_quadratic_bracket
    {f : ℝ → ℝ} {R a b₁ b₂ err extra : ℝ}
    (hR : 0 ≤ R) (hcut : b₁ ≤ b₂) (hErr : 0 ≤ err) (hExtra : 0 < extra)
    (hf : ∀ r ∈ Icc 0 R, |f r - r^2| ≤ err) :
    let radiusErr := max |b₁ - a| |b₂ - a| + err + extra
    0 < a - radiusErr → a + radiusErr ≤ R^2 →
    let lo := Real.sqrt (a - radiusErr)
    let hi := Real.sqrt (a + radiusErr)
    lo ≤ hi ∧ f lo < b₁ ∧ b₂ < f hi ∧
      {r | r ∈ Icc 0 R ∧ b₁ ≤ f r ∧ f r < b₂} =
        {r | r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂} := by
  intro radiusErr ha hTop lo hi
  have hMax₁ : |b₁ - a| ≤ max |b₁ - a| |b₂ - a| := le_max_left ..
  have hMax₂ : |b₂ - a| ≤ max |b₁ - a| |b₂ - a| := le_max_right ..
  have hRad : 0 < radiusErr := by dsimp [radiusErr]; positivity
  have hlo : lo^2 = a - radiusErr := Real.sq_sqrt ha.le
  have hhi₀ : 0 ≤ a + radiusErr := by linarith only [ha, hRad]
  have hhi : hi^2 = a + radiusErr := Real.sq_sqrt hhi₀
  have hLoHi : lo ≤ hi := Real.sqrt_le_sqrt (by linarith only [hRad])
  have hHiR : hi ≤ R := le_of_sq_le_sq (hhi.trans_le hTop) hR
  have hloR : lo ∈ Icc (0:ℝ) R := ⟨Real.sqrt_nonneg _, hLoHi.trans hHiR⟩
  have hhiR : hi ∈ Icc (0:ℝ) R := ⟨Real.sqrt_nonneg _, hHiR⟩
  have hl := (abs_le.mp (hf lo hloR)).2
  have hh := (abs_le.mp (hf hi hhiR)).1
  have hB₁ := (abs_le.mp hMax₁).1
  have hB₂ := (abs_le.mp hMax₂).2
  have hloF : f lo < b₁ := by dsimp only [radiusErr] at hlo; linarith only [hlo, hl, hB₁, hExtra]
  have hhiF : b₂ < f hi := by dsimp only [radiusErr] at hhi; linarith only [hhi, hh, hB₂, hExtra]
  refine ⟨hLoHi, hloF, hhiF, ?_⟩
  ext r
  change (r ∈ Icc 0 R ∧ b₁ ≤ f r ∧ f r < b₂) ↔ (r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂)
  constructor
  · rintro ⟨hr, hr₁, hr₂⟩
    have hrE := abs_le.mp (hf r hr)
    refine ⟨⟨le_of_sq_le_sq ?_ hr.1, le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩, hr₁, hr₂⟩
    · rw [hlo]
      dsimp only [radiusErr]
      linarith only [hr₁, hrE.2, hB₁, hExtra]
    · rw [hhi]
      dsimp only [radiusErr]
      linarith only [hr₂, hrE.1, hB₂, hExtra]
  · exact fun ⟨hr, h₁, h₂⟩ => ⟨Icc_subset_Icc hloR.1 hHiR hr, h₁, h₂⟩

theorem normalized_clipped_quadratic_shell_tendsto
    {I : Type*} {F : Filter I}
    {f f' weight : I → ℝ → ℝ} {modelWeight : ℝ → ℝ}
    {b₁ b₂ step err cap : I → ℝ}
    {R a Δ v cap₀ : ℝ}
    (ha : 0 < a) (hR : Real.sqrt a < R) (hΔ : 0 < Δ)
    (hcap : Tendsto cap F (𝓝 cap₀)) (hBoundary : Real.sqrt a * v ≠ cap₀)
    (hModel : Continuous modelWeight) (hModel₀ : 0 ≤ modelWeight (Real.sqrt a))
    (hb₁ : Tendsto b₁ F (𝓝 a)) (hb₂ : Tendsto b₂ F (𝓝 a))
    (hStep : Tendsto step F (𝓝 0)) (hErr : Tendsto err F (𝓝 0))
    (hData : ∀ᶠ i in F, 0 < step i ∧ 0 ≤ err i ∧ b₂ i - b₁ i = step i * Δ ∧
      ContinuousOn (weight i) (Icc 0 R) ∧
      ∀ r ∈ Icc 0 R,
        |f i r - r^2| ≤ err i ∧ HasDerivAt (f i) (f' i r) r ∧
          |f' i r - 2 * r| ≤ err i ∧ |weight i r - modelWeight r| ≤ err i ∧ 0 ≤ weight i r) :
    Tendsto (fun i => (∫ r in {r | r ∈ Icc 0 R ∧ b₁ i ≤ f i r ∧ f i r < b₂ i} ∩
      {r | r * v ≤ cap i}, weight i r) / step i) F
      (𝓝 (if Real.sqrt a * v < cap₀ then modelWeight (Real.sqrt a) * (Δ / (2 * Real.sqrt a)) else 0)) := by
  let r₀ := Real.sqrt a
  change 0 ≤ modelWeight r₀ at hModel₀
  let error (i : I) := max |b₁ i - a| |b₂ i - a| + err i + step i
  let lo (i : I) := Real.sqrt (a - error i)
  let hi (i : I) := Real.sqrt (a + error i)
  let shell (i : I) := {r | r ∈ Icc 0 R ∧ b₁ i ≤ f i r ∧ f i r < b₂ i}
  let core (i : I) := {r | r ∈ Icc (lo i) (hi i) ∧ b₁ i ≤ f i r ∧ f i r < b₂ i}
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr ha
  have hR₀ : 0 ≤ R := hr₀.le.trans hR.le
  have hError : Tendsto error F (𝓝 0) := by
    have h₁ : Tendsto (fun i => |b₁ i - a|) F (𝓝 0) := by simpa only [sub_self, abs_zero] using (hb₁.sub_const a).abs
    have h₂ : Tendsto (fun i => |b₂ i - a|) F (𝓝 0) := by simpa only [sub_self, abs_zero] using (hb₂.sub_const a).abs
    simpa only [max_self, add_zero] using ((h₁.max h₂).add hErr).add hStep
  have hlo : Tendsto lo F (𝓝 r₀) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := a)).sub hError).sqrt
  have hhi : Tendsto hi F (𝓝 r₀) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := a)).add hError).sqrt
  have hData' : ∀ᶠ i in F, lo i ≤ hi i ∧ f i (lo i) < b₁ i ∧ b₂ i < f i (hi i) ∧
      Icc (lo i) (hi i) ⊆ Icc 0 R ∧ shell i = core i := by
    have hLoPos : ∀ᶠ i in F, 0 < a - error i := by
      have h : Tendsto (fun i => a - error i) F (𝓝 a) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub hError
      exact h.eventually (Ioi_mem_nhds ha)
    have hR₂ : a < R^2 := by
      rw [← Real.sq_sqrt ha.le]
      exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hr₀.le, abs_of_nonneg hR₀])
    have hUpper : ∀ᶠ i in F, a + error i < R^2 := by
      have h : Tendsto (fun i => a + error i) F (𝓝 a) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hError
      exact h.eventually (Iio_mem_nhds hR₂)
    filter_upwards [hData, hLoPos, hUpper] with i h hL hU
    have hb : b₁ i ≤ b₂ i := sub_nonneg.mp (h.2.2.1.symm ▸ mul_nonneg h.1.le hΔ.le)
    obtain ⟨hh, hLeft, hRight, hEq⟩ := radial_shell_quadratic_bracket hR₀ hb h.2.1 h.1
      (fun r hr => (h.2.2.2.2 r hr).1) hL hU.le
    refine ⟨hh, hLeft, hRight, Icc_subset_Icc (Real.sqrt_nonneg _) ?_, hEq⟩
    have hNonneg : 0 ≤ error i := by
      dsimp [error]
      exact add_nonneg (add_nonneg ((abs_nonneg _).trans (le_max_left ..)) h.2.1) h.1.le
    exact le_of_sq_le_sq ((Real.sq_sqrt (add_nonneg ha.le hNonneg)).trans_le hU.le) hR₀
  have hCore : ∀ᶠ i in F, core i ⊆ Icc (lo i) (hi i) := .of_forall fun _ _ h => h.1
  have hMain : Tendsto (fun i => (∫ r in core i, weight i r) / step i) F
      (𝓝 (modelWeight r₀ * (Δ / (2 * r₀)))) := by
    let oscillation (i : I) : ℝ :=
      sSup ((fun r : ℝ => |modelWeight r - modelWeight r₀|) '' Icc (lo i) (hi i))
    have hCompact (i : I) : IsCompact ((fun r : ℝ => |modelWeight r - modelWeight r₀|) '' Icc (lo i) (hi i)) :=
      isCompact_Icc.image ((hModel.sub continuous_const).abs)
    have hNonneg (i : I) (h : lo i ≤ hi i) : 0 ≤ oscillation i := by
      exact (abs_nonneg _).trans (le_csSup (hCompact i).bddAbove ⟨lo i, ⟨le_rfl, h⟩, rfl⟩)
    have hOsc : Tendsto oscillation F (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨δ, hδ, hδRange⟩ := Metric.continuousAt_iff.mp hModel.continuousAt (ε / 2) (half_pos hε)
      filter_upwards [hData', Metric.tendsto_nhds.mp hlo δ hδ, Metric.tendsto_nhds.mp hhi δ hδ]
        with i data hL hU
      have hUpper : oscillation i ≤ ε / 2 := by
        change sSup ((fun r : ℝ => |modelWeight r - modelWeight r₀|) '' Icc (lo i) (hi i)) ≤ ε / 2
        have hNonempty : (((fun r : ℝ => |modelWeight r - modelWeight r₀|) '' Icc (lo i) (hi i))).Nonempty :=
          ⟨|modelWeight (lo i) - modelWeight r₀|, ⟨lo i, ⟨le_rfl, data.1⟩, rfl⟩⟩
        refine csSup_le hNonempty ?_
        rintro _ ⟨r, hr, rfl⟩
        have hR' : dist r r₀ < δ := by
          rw [Real.dist_eq] at hL hU ⊢
          rw [abs_lt] at hL hU ⊢
          exact ⟨hL.1.trans_le (sub_le_sub_right hr.1 _),
            (sub_le_sub_right hr.2 _).trans_lt hU.2⟩
        simpa only [Real.dist_eq] using (hδRange hR').le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hNonneg i data.1)]
      exact hUpper.trans_lt (half_lt_self hε)
    let lower i := 2 * lo i - err i
    let upper i := 2 * hi i + err i
    let wlo i := max 0 (modelWeight r₀ - (err i + oscillation i))
    let whi i := modelWeight r₀ + (err i + oscillation i)
    have hLower : Tendsto lower F (𝓝 (2 * r₀)) := by
      simpa only [sub_zero] using (hlo.const_mul 2).sub hErr
    have hUpper : Tendsto upper F (𝓝 (2 * r₀)) := by
      simpa only [add_zero] using (hhi.const_mul 2).add hErr
    have hWlo : Tendsto wlo F (𝓝 (modelWeight r₀)) := by
      simpa only [add_zero, sub_zero, max_eq_right hModel₀] using
        (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := modelWeight r₀)).sub (hErr.add hOsc))
    have hWhi : Tendsto whi F (𝓝 (modelWeight r₀)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := modelWeight r₀)).add (hErr.add hOsc)
    apply normalized_weighted_shell_tendsto (by positivity : 0 < 2 * r₀) hΔ hLower hUpper hWlo hWhi
    filter_upwards [hData, hData'] with i h data
    obtain ⟨hlohi, hStart, hEnd, hSub, _⟩ := data
    obtain ⟨hStep, hErr, hSep, hCont, hRates⟩ := h
    refine ⟨hlohi, hStart, hEnd, hStep, hSep, le_max_left .., add_nonneg hModel₀ (add_nonneg hErr (hNonneg i hlohi)),
      fun r hr => (hRates r (hSub hr)).2.1, ?_, hCont.mono hSub, ?_⟩
    · intro r hr
      have hSlope := abs_le.mp (hRates r (hSub (Ioo_subset_Icc_self hr))).2.2.1
      constructor <;> dsimp [lower, upper] <;> linarith only [hSlope.1, hSlope.2, hr.1, hr.2]
    · intro r hr
      have hR := hRates r (hSub hr)
      have hWh : |weight i r - modelWeight r₀| ≤ err i + oscillation i := by
        have hOscW : |modelWeight r - modelWeight r₀| ≤ oscillation i :=
          le_csSup (hCompact i).bddAbove ⟨r, hr, rfl⟩
        have hTri := abs_add_le (weight i r - modelWeight r) (modelWeight r - modelWeight r₀)
        rw [sub_add_sub_cancel] at hTri
        exact hTri.trans (add_le_add hR.2.2.2.1 hOscW)
      obtain ⟨hLow, hHigh⟩ := abs_le.mp hWh
      exact ⟨max_le hR.2.2.2.2 (by linarith only [hLow]), by change weight i r ≤ modelWeight r₀ + (err i + oscillation i); linarith only [hHigh]⟩
  have hClip := clipped_radial_integral_tendsto hBoundary hlo hhi hcap hCore hMain
  apply hClip.congr'
  filter_upwards [hData'] with i h
  change (∫ r in core i ∩ {r | r * v ≤ cap i}, weight i r) / step i =
    (∫ r in shell i ∩ {r | r * v ≤ cap i}, weight i r) / step i
  rw [h.2.2.2.2]



theorem normalized_clipped_quadratic_shell_le
    {f f' weight : ℝ → ℝ} {R a b₁ b₂ err step Δ K : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) (hStep : 0 < step) (hErr : 0 ≤ err) (hK : 0 ≤ K)
    (hGap : b₂ - b₁ = step * Δ) (hDerivative : err ≤ Real.sqrt (a / 2))
    (hError : max |b₁ - a| |b₂ - a| + err + step ≤ a / 2)
    (hTop : a + max |b₁ - a| |b₂ - a| + err + step ≤ R^2)
    {clip : Set ℝ}
    (hCont : ContinuousOn weight (Icc 0 R))
    (hData : ∀ r ∈ Icc 0 R,
      |f r - r^2| ≤ err ∧ HasDerivAt f (f' r) r ∧ |f' r - 2 * r| ≤ err ∧ |weight r| ≤ K) :
    |(∫ r in {r | r ∈ Icc 0 R ∧ b₁ ≤ f r ∧ f r < b₂} ∩ clip, weight r) / step| ≤
      K * (Δ / Real.sqrt (a / 2)) := by
  let E := max |b₁ - a| |b₂ - a| + err + step
  let lo := Real.sqrt (a - E)
  let hi := Real.sqrt (a + E)
  let shell := {r | r ∈ Icc 0 R ∧ b₁ ≤ f r ∧ f r < b₂}
  let A := {r | r ∈ Icc lo hi ∧ r ∈ clip ∧ b₁ ≤ f r ∧ f r < b₂}
  have hHalf : 0 < a / 2 := half_pos ha
  have hLow : a / 2 ≤ a - E := by dsimp [E]; linarith only [hError]
  have hPos : 0 < a - E := hHalf.trans_le hLow
  have hTop' : a + E ≤ R^2 := by dsimp [E]; linarith only [hTop]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hCut : b₁ ≤ b₂ := sub_nonneg.mp (hGap.symm ▸ mul_nonneg hStep.le hΔ)
  obtain ⟨_, _, _, hSet⟩ := radial_shell_quadratic_bracket hR hCut hErr hStep
    (fun r hr => (hData r hr).1) hPos hTop'
  have hHi : hi ≤ R := le_of_sq_le_sq ((Real.sq_sqrt (add_nonneg ha.le hE)).trans_le hTop') hR
  have hSub : Icc lo hi ⊆ Icc 0 R := Icc_subset_Icc (Real.sqrt_nonneg _) hHi
  have hS : shell ∩ clip = A := by
    rw [show shell = {r | r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂} from hSet]
    ext r
    simp only [mem_inter_iff, A, mem_ofPred_eq]
    tauto
  have hSlope : ∀ r ∈ Ioo lo hi, Real.sqrt (a / 2) ≤ f' r := by
    intro r hr
    have hRadius : Real.sqrt (a / 2) ≤ r := (Real.sqrt_le_sqrt hLow).trans hr.1.le
    have hDer := (abs_le.mp (hData r (hSub (Ioo_subset_Icc_self hr))).2.2.1).1
    linarith only [hRadius, hDer, hDerivative]
  have hIntegrable : IntegrableOn weight A := by
    exact ((hCont.mono hSub).integrableOn_compact isCompact_Icc).mono_set (fun _ h => h.1)
  have hBound := clipped_weighted_shell_le (Real.sqrt_pos.mpr hHalf) hCut hK
    (fun r hr => (hData r (hSub hr)).2.1) hSlope
    (fun r hr => (hData r (hSub hr)).2.2.2) hIntegrable
  change |(∫ r in shell ∩ clip, weight r) / step| ≤ _
  rw [hS, abs_div, abs_of_pos hStep]
  apply (div_le_iff₀ hStep).mpr
  rw [hGap] at hBound
  exact hBound.trans_eq (by ring)

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell
