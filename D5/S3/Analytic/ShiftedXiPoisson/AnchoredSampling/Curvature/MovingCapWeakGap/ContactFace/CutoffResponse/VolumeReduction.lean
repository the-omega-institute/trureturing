/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Comparison of actual cutoff volume increments with a shifted shell. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.AngularSlice
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction

noncomputable section

open Set MeasureTheory
open Set MeasureTheory Filter
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
open Filter Set
open scoped Topology ENNReal
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchDisagreementCoefficient MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactSublevelVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSignedDensity
open Set MeasureTheory Filter Real
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchDisagreementCoefficient
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ReflectedQuadraticSlice
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchVariableGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.AngularSlice

private theorem shell_measure_as_sublevels {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Set X} {E : X → ℝ} {b₁ b₂ : ℝ}
    (hs : MeasurableSet s) (hE : Measurable E) (hFinite : μ s ≠ ⊤) (hCut : b₁ ≤ b₂) :
    μ.real {p | p ∈ s ∧ E p < b₂} - μ.real {p | p ∈ s ∧ E p < b₁} =
      μ.real {p | p ∈ s ∧ b₁ ≤ E p ∧ E p < b₂} := by
  let A := s ∩ E ⁻¹' Iio b₁
  let B := s ∩ E ⁻¹' Iio b₂
  have hA : MeasurableSet A := hs.inter (hE measurableSet_Iio)
  have hAB : A ⊆ B := fun _ hp => ⟨hp.1, hp.2.trans_le hCut⟩
  have hFin : μ B ≠ ⊤ := ne_top_of_le_ne_top hFinite (measure_mono inter_subset_left)
  have hSet : B \ A = {p | p ∈ s ∧ b₁ ≤ E p ∧ E p < b₂} := by
    ext p
    change (p ∈ s ∧ E p < b₂) ∧ ¬ (p ∈ s ∧ E p < b₁) ↔ _
    simp only [Set.mem_ofPred_eq, not_and, not_lt]
    tauto
  change μ.real B - μ.real A = _
  rw [← measureReal_sdiff hAB hA hFin, hSet]

private theorem cutoff_difference_from_slice_comparison {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : X → ℝ → ℝ} {S₁ S₂ W : X → ℝ} {b₁ b₂ ε : ℝ}
    (hF : ∀ x, Measurable (F x)) (hCut : b₁ ≤ b₂)
    (hS₁ : Integrable S₁ μ) (hS₂ : Integrable S₂ μ) (hW : Integrable W μ) :
    let L (b : ℝ) (x : X) := volume.real {u : ℝ | u ∈ Icc 0 1 ∧ F x u < b}
    Integrable (fun x => W x * L b₁ x) μ →
    Integrable (fun x => W x * L b₂ x) μ →
    (∀ᵐ x ∂μ, |(S₂ x - S₁ x) - W x * (L b₂ x - L b₁ x)| ≤ ε * W x) →
    |((∫ x, S₂ x ∂μ) - (∫ x, S₁ x ∂μ)) -
      (∫ x, W x * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ b₁ ≤ F x u ∧ F x u < b₂} ∂μ)| ≤
      ε * (∫ x, W x ∂μ) := by
  intro L hL₁ hL₂ hError
  have hDiff (x : X) : L b₂ x - L b₁ x =
      volume.real {u : ℝ | u ∈ Icc 0 1 ∧ b₁ ≤ F x u ∧ F x u < b₂} := by
    exact shell_measure_as_sublevels volume measurableSet_Icc (hF x)
      (isCompact_Icc.measure_lt_top.ne) hCut
  have hEq : (∫ x, W x * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ b₁ ≤ F x u ∧ F x u < b₂} ∂μ) =
      (∫ x, W x * L b₂ x ∂μ) - (∫ x, W x * L b₁ x ∂μ) := by
    rw [← integral_sub hL₂ hL₁]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← hDiff, mul_sub]
  rw [hEq, ← integral_sub hL₂ hL₁, ← integral_sub hS₂ hS₁]
  let C (b : ℝ) (x : X) := W x * L b x
  change |(∫ a, (S₂ - S₁) a ∂μ) - (∫ a, (C b₂ - C b₁) a ∂μ)| ≤ _
  rw [← integral_sub (hS₂.sub hS₁) (show Integrable (C b₂ - C b₁) μ from hL₂.sub hL₁),
    ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae ((hS₂.sub hS₁).sub (hL₂.sub hL₁)).abs (hW.const_mul _)
  filter_upwards [hError] with x hx
  change |(S₂ x - S₁ x) - (W x * L b₂ x - W x * L b₁ x)| ≤ ε * W x
  simpa only [mul_sub] using hx


private theorem weighted_shell_integral_eq_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {W : X → ℝ} {F : X × ℝ → ℝ} {clip : Set X} {b₁ b₂ : ℝ} (hF : Measurable F)
    (hClip : MeasurableSet clip) :
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    let A := {z : X × ℝ | z.1 ∈ clip ∧ b₁ ≤ F z ∧ F z < b₂}
    Integrable (A.indicator (fun z => W z.1)) (μ.prod ν) →
    (∫ x, W x * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ x ∈ clip ∧ b₁ ≤ F (x, u) ∧ F (x, u) < b₂} ∂μ) =
      ∫ z, A.indicator (fun z => W z.1) z ∂μ.prod ν := by
  intro ν A hInt
  have hA : MeasurableSet A := (measurable_fst hClip).inter (hF measurableSet_Ico)
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards [] with x
  change W x * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ x ∈ clip ∧ b₁ ≤ F (x, u) ∧ F (x, u) < b₂} =
    ∫ u, A.indicator (fun z => W z.1) (x, u) ∂ν
  have hs := (measurable_prodMk_left (x := x)) hA
  have hSet : {u : ℝ | u ∈ Icc 0 1 ∧ x ∈ clip ∧ b₁ ≤ F (x, u) ∧ F (x, u) < b₂}
      = (Prod.mk x ⁻¹' A) ∩ Icc 0 1 := by
    ext u
    simp only [A, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  rw [show (fun u => A.indicator (fun z => W z.1) (x, u)) =
      (Prod.mk x ⁻¹' A).indicator (fun _ => W x) from rfl, integral_indicator hs,
    setIntegral_const, smul_eq_mul, measureReal_restrict_apply hs, hSet, mul_comm]


private theorem cutoff_volume_comparison_prod {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {W S₁ S₂ : X → ℝ} {F : X × ℝ → ℝ}
    {b₁ b₂ ε : ℝ} (hF : Measurable F) (hb : b₁ ≤ b₂)
    (hW : Integrable W μ)
    (hS₁ : Integrable S₁ μ) (hS₂ : Integrable S₂ μ) :
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    let S (b : ℝ) (x : X) := volume.real {u : ℝ | u ∈ Icc (0:ℝ) 1 ∧ F (x, u) < b}
    let shell := {q : X × ℝ | b₁ ≤ F q ∧ F q < b₂}
    (∀ᵐ x ∂μ, |(S₂ x - S₁ x) - W x * (S b₂ x - S b₁ x)| ≤ ε * W x) →
    |((∫ x, S₂ x ∂μ) - (∫ x, S₁ x ∂μ)) - (∫ z, shell.indicator (fun q => W q.1) z ∂μ.prod ν)| ≤
      ε * (∫ x, W x ∂μ) := by
  intro ν S shell hError
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hWProd : Integrable (fun q : X × ℝ => W q.1) (μ.prod ν) := by
    have h₀ := hW.mul_prod (integrable_const (μ := ν) (1:ℝ))
    simpa only [mul_one] using h₀
  have hS (b : ℝ) : Integrable (fun x => W x * S b x) μ := by
    let A := F ⁻¹' Iio b
    have hA : MeasurableSet A := hF measurableSet_Iio
    have hi := (hWProd.indicator hA).integral_prod_left
    apply hi.congr
    refine .of_forall fun x => ?_
    have hs : MeasurableSet (Prod.mk x ⁻¹' A) := measurable_prodMk_left hA
    have hSet : {u : ℝ | u ∈ Icc 0 1 ∧ F (x, u) < b} = (Prod.mk x ⁻¹' A) ∩ Icc 0 1 := by
      ext u
      simp only [A, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Iio]
      tauto
    change (∫ u, A.indicator (fun q : X × ℝ => W q.1) (x, u) ∂ν) = W x * _
    rw [show (fun u => A.indicator (fun q : X × ℝ => W q.1) (x, u)) =
        (Prod.mk x ⁻¹' A).indicator (fun _ => W x) from rfl, integral_indicator hs, setIntegral_const, smul_eq_mul]
    rw [measureReal_restrict_apply hs]
    change (_ * W x) = W x * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ F (x, u) < b}
    rw [hSet, mul_comm]
  have hComparison := cutoff_difference_from_slice_comparison μ (fun x => hF.comp measurable_prodMk_left)
    hb hS₁ hS₂ hW (hS b₁) (hS b₂) hError
  have hShell : Integrable (shell.indicator (fun q : X × ℝ => W q.1)) (μ.prod ν) :=
    hWProd.indicator (hF measurableSet_Ico)
  have hId := weighted_shell_integral_eq_prod μ (W := W) (b₁ := b₁) (b₂ := b₂) hF (clip := univ) MeasurableSet.univ
  simp only [mem_univ, true_and] at hId
  have hEq := hId hShell
  simp only [Function.comp_apply] at hComparison
  rw [hEq] at hComparison
  linarith only [hComparison]

private theorem compact_depth_cutoff_reduction {t d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (x : ℝ × ℝ) {E₁ E₂ : Set ((ℝ × ℝ) × ℝ)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) (hΩFinite : volume Ω ≠ ⊤)
    (hSupport₁ : ∀ p u, (d • p + x, u) ∈ E₁ → p ∈ Ω)
    (hSupport₂ : ∀ p u, (d • p + x, u) ∈ E₂ → p ∈ Ω)
    {F : (ℝ × ℝ) × ℝ → ℝ} {W : ℝ × ℝ → ℝ} {b₁ b₂ ε C M : ℝ}
    (hF : Measurable F) (hW : Measurable W)
    (hb : b₁ ≤ b₂) (hε : 0 ≤ ε) (hC : 0 ≤ C) (_hM : 0 ≤ M)
    (hWBound : ∀ p ∈ Ω, 0 ≤ W p ∧ W p ≤ M) :
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    let slice (E : Set ((ℝ × ℝ) × ℝ)) (p : ℝ × ℝ) :=
      (volume : Measure ℝ) (Prod.mk (d • p + x) ⁻¹' E)
    let S (E : Set ((ℝ × ℝ) × ℝ)) (p : ℝ × ℝ) := (slice E p).toReal / (t * d)
    let A : Set ((ℝ × ℝ) × ℝ) := {z | z.1 ∈ Ω ∧ b₁ ≤ F z ∧ F z < b₂}
    let avg (p : ℝ × ℝ) (b : ℝ) := volume.real {u : ℝ | u ∈ Icc 0 1 ∧ F (p, u) < b}
    (∀ p ∈ Ω, slice E₁ p < ⊤ ∧ |S E₁ p - W p * avg p b₁| ≤ C * W p) →
    (∀ p ∈ Ω, slice E₂ p < ⊤ ∧ |S E₂ p - W p * avg p b₂| ≤ C * W p) →
    (∀ p ∈ Ω, |(S E₂ p - S E₁ p) - W p * (avg p b₂ - avg p b₁)| ≤ ε * W p) →
    |(volume.real E₂ - volume.real E₁) / (t * d^3)-
        (∫ z, A.indicator (fun q => W q.1) z ∂volume.prod ν)| ≤ ε * M * volume.real Ω := by
  intro ν slice S A avg hBound₁ hBound₂ hError
  let μ := (volume : Measure (ℝ × ℝ)).restrict Ω
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩFinite
  have hOn : ∀ᵐ p ∂μ, p ∈ Ω := ae_restrict_mem hΩ
  have hWi : Integrable W μ := by
    apply (integrable_const (μ := μ) M).mono' hW.aestronglyMeasurable
    filter_upwards [hOn] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hWBound p hp).1]
    exact (hWBound p hp).2
  have hAvg (p : ℝ × ℝ) (b : ℝ) : avg p b ≤ 1 := by
    have hFin : (volume : Measure ℝ) (Icc 0 1) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
    exact (measureReal_mono (fun _ h => h.1) hFin).trans_eq (by simp)
  have hEndpoint (E : Set ((ℝ × ℝ) × ℝ)) (hE : MeasurableSet E) (b : ℝ)
      (hSupp : ∀ p u, (d • p + x, u) ∈ E → p ∈ Ω)
      (hLocal : ∀ p ∈ Ω, slice E p < ⊤ ∧ |S E p - W p * avg p b| ≤ C * W p) :
      Integrable (S E) μ ∧ volume.real E / (t * d^3) = ∫ p, S E p ∂μ := by
    have hFinite (p : ℝ × ℝ) : slice E p < ⊤ := by
      by_cases hp : p ∈ Ω
      · exact (hLocal p hp).1
      · have hEmpty : (Prod.mk (d • p + x) ⁻¹' E) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun u hu => hp (hSupp p u hu)
        simp [slice, hEmpty]
    have hSlice : Measurable (slice E) := (measurable_measure_prodMk_left hE).comp (by fun_prop)
    have hMeas : Measurable (S E) := hSlice.ennreal_toReal.div_const _
    have hIntegrable : Integrable (S E) μ := by
      apply (integrable_const (μ := μ) (M + C * M)).mono' hMeas.aestronglyMeasurable
      filter_upwards [hOn] with p hp
      have hpNonneg : 0 ≤ S E p := div_nonneg ENNReal.toReal_nonneg (by positivity)
      have hW0 := (hWBound p hp).1
      have hZa : W p * avg p b ≤ M :=
        (mul_le_of_le_one_right hW0 (hAvg p b)).trans (hWBound p hp).2
      have hZb := mul_le_mul_of_nonneg_left (hWBound p hp).2 hC
      rw [Real.norm_eq_abs, abs_of_nonneg hpNonneg]
      linarith only [(abs_le.mp (hLocal p hp).2).2, hZa, hZb]
    refine ⟨hIntegrable, ?_⟩
    have hFinite' : ∀ᵐ z : ℝ × ℝ ∂volume, (volume : Measure ℝ) (Prod.mk z ⁻¹' E) < ⊤ := by
      refine .of_forall fun z => ?_
      let p := d⁻¹ • (z - x)
      have hp : d • p + x = z := by
        simp [p, smul_smul, mul_inv_cancel₀ hd.ne']
      have hh := hFinite p
      simpa only [slice, hp] using hh
    calc
      _ = ∫ p, S E p := normalized_volume_eq_integral hE hFinite' ht hd x
      _ = ∫ p, S E p ∂μ := by
        have hOff (p : ℝ × ℝ) (hp : p ∈ univ \ Ω) : S E p = 0 := by
          have hEmpty : (Prod.mk (d • p + x) ⁻¹' E) = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun u hu => hp.2 (hSupp p u hu)
          simp [S, slice, hEmpty]
        simpa only [setIntegral_univ] using
          (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) MeasurableSet.univ (subset_univ Ω) hOff)
  obtain ⟨hSi₁, hV₁⟩ := hEndpoint E₁ hE₁ b₁ hSupport₁ hBound₁
  obtain ⟨hSi₂, hV₂⟩ := hEndpoint E₂ hE₂ b₂ hSupport₂ hBound₂
  have hI := cutoff_volume_comparison_prod μ hF hb hWi hSi₁ hSi₂
    (hOn.mono fun p hp => hError p hp)
  let shell : Set ((ℝ × ℝ) × ℝ) := {p | b₁ ≤ F p ∧ F p < b₂}
  have hShell : MeasurableSet shell := hF measurableSet_Ico
  have hProduct : (μ.prod ν) = (volume.prod ν).restrict (Ω ×ˢ univ) := by
    simpa only [Measure.restrict_univ] using Measure.prod_restrict (μ := volume) (ν := ν) Ω univ
  have hEq : (∫ z, shell.indicator (fun q => W q.1) z ∂μ.prod ν) =
      ∫ z, A.indicator (fun q => W q.1) z ∂volume.prod ν := by
    rw [hProduct, ← integral_indicator (hΩ.prod MeasurableSet.univ)]
    apply integral_congr_ae
    refine .of_forall fun q => ?_
    rw [indicator_indicator]
    congr 1
    ext p
    simp only [A, shell, mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq]
  change |((∫ p, S E₂ p ∂μ) - (∫ p, S E₁ p ∂μ))-
    (∫ z, shell.indicator (fun q => W q.1) z ∂μ.prod ν)| ≤ _ at hI
  rw [hEq, ← hV₁, ← hV₂, ← sub_div] at hI
  have hWint : (∫ p, W p ∂μ) ≤ M * volume.real Ω := by
    have h := integral_mono_ae hWi (integrable_const M) (hOn.mono fun p hp => (hWBound p hp).2)
    simpa [μ, integral_const, smul_eq_mul, mul_comm, measureReal_restrict_apply MeasurableSet.univ] using h
  refine hI.trans ?_
  calc
    _ ≤ ε * (M * volume.real Ω) := mul_le_mul_of_nonneg_left hWint (by positivity)
    _ = _ := by ring

private theorem actual_radial_depth_clip {t d r : ℝ} {x v : ℝ × ℝ}
    (ht : 0 < t) (hd : 0 < d) :
    let z := (d * r) • v + x
    0 < z.1 → t * (z.1 + z.2) < 1 →
    (restoredDepth t z ∈ depthTriangle 1 ↔ r * (v.1 - v.2) ≤ (x.2 - x.1) / d) := by
  intro z hz₁ hzsum
  have hLow : 0 < 1 - t * (z.2 + z.1) := by linarith only [hzsum]
  have hOrd : 1 - t * (z.2 + z.1) < 1 - t * (z.2 - z.1) := by
    nlinarith only [mul_pos ht hz₁]
  have hCap : 1 - t * (z.2 - z.1) ≤ 1 ↔ z.1 ≤ z.2 := by
    constructor
    · intro h
      have h' : 0 ≤ t * (z.2 - z.1) := by linarith only [h]
      linarith only [nonneg_of_mul_nonneg_right h' ht]
    · intro h
      linarith only [mul_nonneg ht.le (sub_nonneg.mpr h)]
  change (0 < 1 - t * (z.2 + z.1) ∧ 1 - t * (z.2 + z.1) < 1 - t * (z.2 - z.1) ∧
    1 - t * (z.2 - z.1) ≤ 1) ↔ _
  simp only [hLow, hOrd, true_and, hCap, le_div_iff₀ hd]
  change d * r * v.1 + x.1 ≤ d * r * v.2 + x.2 ↔ r * (v.1 - v.2) * d ≤ x.2 - x.1
  constructor <;> intro h <;> linarith only [h,
    show r * (v.1 - v.2) * d = d * r * v.1 - d * r * v.2 by ring]

private theorem branch_event_measurable {rho t w a : ℝ} {dir : ℝ × ℝ}
    (hc : capAt rho (t, w) ∈ Ioo 0 1) : MeasurableSet (branchDisagreementEvent rho w a dir t) := by
  have hg := contactSamples_measurable rho (contactInfimum rho (t, w) + a * t^2) (t, w) dir ⟨hc.1.le, hc.2.le⟩
  have hp := measure_branch_gate t (show Measurable (fun b => arcsin (t * b)) by fun_prop) hg
  have hm := measure_branch_gate t (show Measurable (fun b => π - arcsin (t * b)) by fun_prop) hg
  exact (hp.diff hm).union (hm.diff hp)

private theorem branch_slice_finite {rho t w a : ℝ} {dir z : ℝ × ℝ} (ht : 0 < t) :
    (volume : Measure ℝ) (Prod.mk z ⁻¹' branchDisagreementEvent rho w a dir t) < ⊤ := by
  have hSub : Prod.mk z ⁻¹' branchDisagreementEvent rho w a dir t ⊆ Icc (-t⁻¹) t⁻¹ := by
    intro b h
    have hB : |t * b| < 1 := by
      rcases h with h | h
      exacts [h.1.1, h.1.1]
    rw [abs_mul, abs_of_pos ht, ← lt_div_iff₀' ht, one_div] at hB
    exact abs_le.mp hB.le
  exact measure_mono hSub |>.trans_lt isCompact_Icc.measure_lt_top

private theorem cutoff_chart_compares_with_both_bounds
    {rho t w d H D R M G J b₁ b₂ : ℝ} {x : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (ht : 0 < t) (hd : 0 < d) (hH : 0 < H) (hD : 0 < D) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hG : 0 < G) (hJ : 0 ≤ J) (hb : b₁ ≤ b₂)
    (hCap : capAt rho (t, w) ∈ Ioo 0 1) (hDen : 0 < 1 - t * w)
    (hx₀ : 0 < x.1) (hxSep : 0 < capSep rho (t, w, x))
    (hx : depths (t, x) ∈ depthTriangle 1)
    (hMargin : 4 * t^2 * d^2 * J ≤ G / 2) :
    let dir := movingJointDirection rho (capAt rho (t, w)) w (t, x)
    contactHessian rho (t, w) (depths (t, x), dir) = contactInfimum rho (t, w) →
    let E (b : ℝ) := branchDisagreementEvent rho w (d^2 * b) dir t
    let Disk := {q : ℝ × ℝ | H * q.1^2 + D * q.2^2 ≤ R^2}
    let cap := (x.2 - x.1) / d
    let Ω := Disk ∩ {q | q.1 - q.2 ≤ cap}
    let sample (q : ℝ × ℝ) := d • q + x
    let energy (q : ℝ × ℝ) := normalizedReferenceExcess rho w (t, x, sample q) / d^2
    let g (q : ℝ × ℝ) := rotatedSeparation rho w (t, x, sample q)
    let c (q : ℝ × ℝ) := scaledRotatedMixed rho w (t, x, sample q) / d
    let U (q : ℝ × ℝ) := √((g q)^2 + 4 * t^4 * (d * c q)^2)
    let κ (q : ℝ × ℝ) := 2 * (c q)^2 / (U q + g q)
    let W (q : ℝ × ℝ) := 4 * |c q| / U q
    let F (qu : (ℝ × ℝ) × ℝ) := energy qu.1 - t^2 * κ qu.1 * (1 - qu.2^2)
    let shell := {qu : (ℝ × ℝ) × ℝ | qu.1 ∈ Ω ∧ b₁ ≤ F qu ∧ F qu < b₂}
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    ContinuousOn F (Disk ×ˢ univ) → ContinuousOn W Disk →
    (∀ b ∈ ({b₁, b₂} : Set ℝ), ∀ q β, (sample q, β) ∈ E b → q ∈ Disk) →
    (∀ q ∈ Disk, 0 < (sample q).1 ∧ t * ((sample q).1 + (sample q).2) < 1 ∧
      0 < capSep rho (t, w, sample q) ∧ G / 2 ≤ g q ∧ W q ≤ M ∧ b₂ - energy q ≤ J) →
    |(volume.real (E b₂) - volume.real (E b₁)) / (t * d^3) -
        (∫ z, shell.indicator (fun q => W q.1) z ∂volume.prod ν)| ≤
      min ((2 * d^2 * t^2 / G * (b₂ - b₁)) * M * volume.real Ω) (2 * (2 * d^2 * J * t^2 / G) * M * volume.real Ω) := by
  intro dir hOpt E Disk cap Ω sample energy g c U κ W F shell ν hF hW hSupp hData
  have hDisk : IsCompact Disk := by
    let L := max (R / √H) (R / √D)
    have hClosed : IsClosed Disk := isClosed_le (by fun_prop) continuous_const
    have hB : Disk ⊆ Metric.closedBall (0 : ℝ × ℝ) L := by
      intro q hq
      have hQ : H * q.1^2 + D * q.2^2 ≤ R^2 := hq
      have hAbs (q : ℝ) (a : ℝ) (ha : 0 < a) (h : a * q^2 ≤ R^2) : |q| ≤ R / √a := by
        apply (le_div_iff₀ (sqrt_pos.mpr ha)).mpr
        apply le_of_sq_le_sq _ hR
        rw [mul_pow, sq_abs, sq_sqrt ha.le, mul_comm]
        exact h
      have hx := hAbs q.1 H hH (by nlinarith only [hQ, mul_nonneg hD.le (sq_nonneg q.2)])
      have hy := hAbs q.2 D hD (by nlinarith only [hQ, mul_nonneg hH.le (sq_nonneg q.1)])
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (hx.trans (le_max_left ..)) (hy.trans (le_max_right ..))
    exact (isCompact_closedBall (0 : ℝ × ℝ) L).of_isClosed_subset hClosed hB
  have hΩ : MeasurableSet Ω := hDisk.measurableSet.inter (measurableSet_le (by fun_prop) measurable_const)
  have hΩFin : volume Ω ≠ ⊤ := ne_top_of_le_ne_top hDisk.measure_lt_top.ne (measure_mono inter_subset_left)
  have hWs (q : ℝ × ℝ) (hq : q ∈ Ω) : 0 ≤ W q ∧ W q ≤ M := ⟨by dsimp [W]; positivity, (hData q hq.1).2.2.2.2.1⟩
  have hFeas (q : ℝ × ℝ) (hq : q ∈ Disk) :
      depths (t, sample q) ∈ depthTriangle 1 ↔ q.1 - q.2 ≤ cap := by
    have hMap : restoredDepth t (sample q) = depths (t, sample q) := by
      ext <;> dsimp [restoredDepth, depths] <;> ring
    have hSample : (d * (1:ℝ)) • q + x = sample q := by simp only [mul_one, sample]
    rw [← hMap]
    have h := actual_radial_depth_clip (r := 1) (v := q) ht hd
      (by rw [hSample]; exact (hData q hq).1) (by rw [hSample]; exact (hData q hq).2.1)
    change (restoredDepth t ((d * 1) • q + x) ∈ depthTriangle 1 ↔ 1 * (q.1 - q.2) ≤ (x.2 - x.1) / d) at h
    simpa only [hSample, one_mul] using h
  have hOn (b : ℝ) (hbp : b ∈ ({b₁, b₂} : Set ℝ)) (q : ℝ × ℝ) (β : ℝ)
      (hp : (sample q, β) ∈ E b) : q ∈ Ω := by
    have hDisk := hSupp b hbp q β hp
    refine ⟨hDisk, (hFeas q hDisk).mp ?_⟩
    have hr : restoredDepth t (sample q) ∈ depthTriangle 1 := by
      rcases hp with hp | hp
      exacts [hp.1.2.1, hp.1.2.1]
    have hh : restoredDepth t (sample q) = depths (t, sample q) := by
      ext <;> dsimp [restoredDepth, depths] <;> ring
    exact hh ▸ hr
  have hLocal (b : ℝ) (hb' : b ≤ b₂) (q : ℝ × ℝ) (hq : q ∈ Ω) :
      (volume : Measure ℝ) (Prod.mk (sample q) ⁻¹' E b) < ⊤ ∧
      |volume.real (Prod.mk (sample q) ⁻¹' E b) / (t * d) -
        W q * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ F (q, u) < b}| ≤ (2 * d^2 * J * t^2 / G) * W q := by
    obtain ⟨hz₀, _, hzSep, hg, hM', hE⟩ := hData q hq.1
    have hz := (hFeas q hq.1).mpr hq.2
    have hg₀ : 0 < g q := (half_pos hG).trans_le hg
    have hJ' : b - energy q ≤ J := (sub_le_sub_right hb' _).trans hE
    have hMargin' := (mul_le_mul_of_nonneg_left hJ' (by positivity : 0 ≤ 4 * t^2 * d^2)).trans (hMargin.trans hg)
    have hComp := actual_cutoff_slice_threshold (b := b) hRho hRoot ht hd hCap hDen hx₀ hz₀ hx hz
      hxSep hzSep hOpt hg₀ hMargin'
    have hU : g q ≤ U q := by
      dsimp [U]
      calc
        _ = √((g q)^2) := (sqrt_sq hg₀.le).symm
        _ ≤ _ := sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hDen' : G ≤ U q + g q := by linarith only [hg, hU]
    have hMax : max 0 (b - energy q) ≤ J := max_le hJ hJ'
    refine ⟨branch_slice_finite ht, ?_⟩
    exact hComp.trans (by
      rw [mul_comm (2 * d^2 * J * t^2 / G)]
      apply mul_le_mul_of_nonneg_left _ (hWs q hq).1
      calc
        _ ≤ 2 * d^2 * J * t^2 / (U q + g q) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMax (by positivity)) (sq_nonneg t))
          (hG.le.trans hDen')
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hG hDen')
  have hPair (q : ℝ × ℝ) (hq : q ∈ Ω) :
      |(volume.real (Prod.mk (sample q) ⁻¹' E b₂) / (t * d) -
         volume.real (Prod.mk (sample q) ⁻¹' E b₁) / (t * d)) -
        W q * (volume.real {u : ℝ | u ∈ Icc 0 1 ∧ F (q, u) < b₂} -
               volume.real {u : ℝ | u ∈ Icc 0 1 ∧ F (q, u) < b₁})| ≤
        (2 * d^2 * t^2 / G * (b₂ - b₁)) * W q := by
    obtain ⟨hz₀, _, hzSep, hg, _, hE⟩ := hData q hq.1
    have hz := (hFeas q hq.1).mpr hq.2
    have hg₀ : 0 < g q := (half_pos hG).trans_le hg
    have hSide (b : ℝ) (hb' : b ≤ b₂) : 4 * t^2 * d^2 * (b - energy q) ≤ g q :=
      (mul_le_mul_of_nonneg_left ((sub_le_sub_right hb' _).trans hE)
        (by positivity : 0 ≤ 4 * t^2 * d^2)).trans (hMargin.trans hg)
    have hComp := actual_cutoff_slice_secant (b₁ := b₁) (b₂ := b₂)
      hRoot ht hd hCap hx₀ hz₀ hx hz hxSep hzSep hOpt hg₀
      (hSide b₁ hb) (hSide b₂ le_rfl)
    have hU : g q ≤ U q := by
      dsimp [U]
      calc
        _ = √((g q)^2) := (sqrt_sq hg₀.le).symm
        _ ≤ _ := sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hDen' : G ≤ U q + g q := by linarith only [hg, hU]
    have hGap := sub_nonneg.mpr hb
    calc
      _ ≤ W q * (2 * d^2 * t^2 / (U q + g q)) * |b₂ - b₁| := hComp
      _ ≤ _ := by
        rw [abs_of_nonneg hGap]
        calc
          _ ≤ W q * (2 * d^2 * t^2 / G) * (b₂ - b₁) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hG hDen') (hWs q hq).1)
              hGap
          _ = _ := by ring
  classical
  let Fext := (Disk ×ˢ (univ : Set ℝ)).piecewise F (fun _ => 0)
  let Wext := Disk.piecewise W (fun _ => 0)
  have hMeasF : Measurable Fext :=
    hF.measurable_piecewise continuous_const.continuousOn (hDisk.measurableSet.prod MeasurableSet.univ)
  have hMeasW : Measurable Wext := hW.measurable_piecewise continuous_const.continuousOn hDisk.measurableSet
  have hEqF (q : ℝ × ℝ) (hq : q ∈ Disk) (u : ℝ) : Fext (q, u) = F (q, u) :=
    piecewise_eq_of_mem _ _ _ ⟨hq, trivial⟩
  have hEqW (q : ℝ × ℝ) (hq : q ∈ Disk) : Wext q = W q :=
    piecewise_eq_of_mem _ _ _ hq
  have hLocalExt (b : ℝ) (hb' : b ≤ b₂) (q : ℝ × ℝ) (hq : q ∈ Ω) :
      (volume : Measure ℝ) (Prod.mk (sample q) ⁻¹' E b) < ⊤ ∧
      |volume.real (Prod.mk (sample q) ⁻¹' E b) / (t * d) -
        Wext q * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ Fext (q, u) < b}| ≤ (2 * d^2 * J * t^2 / G) * Wext q := by
    simpa only [hEqW q hq.1, hEqF q hq.1] using hLocal b hb' q hq
  let εpair := 2 * d^2 * t^2 / G * (b₂ - b₁)
  let εend := 2 * d^2 * J * t^2 / G
  have hεpair : 0 ≤ εpair := mul_nonneg (by positivity) (sub_nonneg.mpr hb)
  have hεend : 0 ≤ εend := by dsimp [εend]; positivity
  have hBoth (q : ℝ × ℝ) (hq : q ∈ Ω) :
      |(volume.real (Prod.mk (sample q) ⁻¹' E b₂) / (t * d) -
         volume.real (Prod.mk (sample q) ⁻¹' E b₁) / (t * d)) -
        W q * (volume.real {u : ℝ | u ∈ Icc 0 1 ∧ F (q, u) < b₂} -
               volume.real {u : ℝ | u ∈ Icc 0 1 ∧ F (q, u) < b₁})| ≤
        min εpair (2 * εend) * W q := by
    rw [min_mul_of_nonneg _ _ (hWs q hq).1]
    refine le_min (hPair q hq) ?_
    let slice (b : ℝ) := volume.real (Prod.mk (sample q) ⁻¹' E b) / (t * d)
    let avg (b : ℝ) := W q * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ F (q, u) < b}
    have he₁ : |slice b₁ - avg b₁| ≤ εend * W q := (hLocal b₁ hb q hq).2
    have he₂ : |slice b₂ - avg b₂| ≤ εend * W q := (hLocal b₂ le_rfl q hq).2
    rw [mul_sub]
    change |(slice b₂ - slice b₁) - (avg b₂ - avg b₁)| ≤ (2 * εend) * W q
    rw [show (slice b₂ - slice b₁) - (avg b₂ - avg b₁) =
      (slice b₂ - avg b₂) - (slice b₁ - avg b₁) by ring]
    exact (abs_sub ..).trans ((add_le_add he₂ he₁).trans_eq (by ring))
  have hBound := compact_depth_cutoff_reduction ht hd x (branch_event_measurable hCap) (branch_event_measurable hCap)
    hΩ hΩFin (hOn b₁ (by simp)) (hOn b₂ (by simp)) hMeasF hMeasW hb
    (ε := min εpair (2 * εend)) (C := εend)
    (le_min hεpair (by positivity)) hεend hM
    (fun q hq => by simpa only [hEqW q hq.1] using hWs q hq) (hLocalExt b₁ hb) (hLocalExt b₂ le_rfl)
    (fun q hq => by simpa only [hEqW q hq.1, hEqF q hq.1, Measure.real, sample, E] using hBoth q hq)
  have hEqS : {z : (ℝ × ℝ) × ℝ | z.1 ∈ Ω ∧ b₁ ≤ Fext z ∧ Fext z < b₂} = shell := by
    ext z
    change (_ ∧ _ ≤ _ ∧ _ < _) ↔ _
    apply and_congr_right
    intro hz
    rw [← Prod.mk.eta (p := z), hEqF z.1 hz.1 z.2]
  change |(volume.real (E b₂) - volume.real (E b₁)) / (t * d^3)-
    (∫ z, {z : (ℝ × ℝ) × ℝ | z.1 ∈ Ω ∧ b₁ ≤ Fext z ∧ Fext z < b₂}.indicator
      (fun q => Wext q.1) z ∂volume.prod ν)| ≤ _ at hBound
  rw [hEqS] at hBound
  have hi : shell.indicator (fun q => Wext q.1) = shell.indicator (fun q => W q.1) := by
    funext z
    by_cases hz : z ∈ shell
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      exact hEqW z.1 hz.1.1
    · simp [indicator_of_notMem hz]
  rw [hi] at hBound
  have hΩ₀ : 0 ≤ volume.real Ω := ENNReal.toReal_nonneg
  simpa only [min_mul_of_nonneg _ _ hM, min_mul_of_nonneg _ _ hΩ₀, εpair, εend] using hBound

theorem cutoff_chart_secant_compares_to_shifted_shell
    {rho t w d H D R M G J b₁ b₂ : ℝ} {x : ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (ht : 0 < t) (hd : 0 < d) (hH : 0 < H) (hD : 0 < D) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hG : 0 < G) (hJ : 0 ≤ J) (hb : b₁ ≤ b₂)
    (hCap : capAt rho (t, w) ∈ Ioo 0 1)
    (hx₀ : 0 < x.1) (hxSep : 0 < capSep rho (t, w, x))
    (hx : depths (t, x) ∈ depthTriangle 1)
    (hMargin : 4 * t^2 * d^2 * J ≤ G / 2) :
    let dir := movingJointDirection rho (capAt rho (t, w)) w (t, x)
    contactHessian rho (t, w) (depths (t, x), dir) = contactInfimum rho (t, w) →
    let E (b : ℝ) := branchDisagreementEvent rho w (d^2 * b) dir t
    let Disk := {q : ℝ × ℝ | H * q.1^2 + D * q.2^2 ≤ R^2}
    let cap := (x.2 - x.1) / d
    let Ω := Disk ∩ {q | q.1 - q.2 ≤ cap}
    let sample (q : ℝ × ℝ) := d • q + x
    let energy (q : ℝ × ℝ) := normalizedReferenceExcess rho w (t, x, sample q) / d^2
    let g (q : ℝ × ℝ) := rotatedSeparation rho w (t, x, sample q)
    let c (q : ℝ × ℝ) := scaledRotatedMixed rho w (t, x, sample q) / d
    let U (q : ℝ × ℝ) := √((g q)^2 + 4 * t^4 * (d * c q)^2)
    let κ (q : ℝ × ℝ) := 2 * (c q)^2 / (U q + g q)
    let W (q : ℝ × ℝ) := 4 * |c q| / U q
    let F (qu : (ℝ × ℝ) × ℝ) := energy qu.1 - t^2 * κ qu.1 * (1 - qu.2^2)
    let shell := {qu : (ℝ × ℝ) × ℝ | qu.1 ∈ Ω ∧ b₁ ≤ F qu ∧ F qu < b₂}
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    ContinuousOn F (Disk ×ˢ univ) → ContinuousOn W Disk →
    (∀ b ∈ ({b₁, b₂} : Set ℝ), ∀ q β, (sample q, β) ∈ E b → q ∈ Disk) →
    (∀ q ∈ Disk, 0 < (sample q).1 ∧ t * ((sample q).1 + (sample q).2) < 1 ∧
      0 < capSep rho (t, w, sample q) ∧ G / 2 ≤ g q ∧ W q ≤ M ∧ b₂ - energy q ≤ J) →
    |(volume.real (E b₂) - volume.real (E b₁)) / (t * d^3) -
        (∫ z, shell.indicator (fun q => W q.1) z ∂volume.prod ν)| ≤
      (2 * d^2 * t^2 / G * (b₂ - b₁)) * M * volume.real Ω := by
  intro dir hOpt E Disk cap Ω sample energy g c U κ W F shell ν hF hW hSupp hData
  have hRho := (radial_threshold_data hRoot).1
  have hDen : 0 < 1 - t * w := (div_pos_iff_of_pos_left hRho.1).mp hCap.1
  have h := cutoff_chart_compares_with_both_bounds hRho hRoot ht hd hH hD hR hM hG hJ hb
    hCap hDen hx₀ hxSep hx hMargin hOpt hF hW hSupp hData
  exact h.trans (min_le_left ..)

theorem cutoff_chart_compares_to_shifted_shell
    {rho t w d H D R M G J b₁ b₂ : ℝ} {x : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (ht : 0 < t) (hd : 0 < d) (hH : 0 < H) (hD : 0 < D) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hG : 0 < G) (hJ : 0 ≤ J) (hb : b₁ ≤ b₂)
    (hCap : capAt rho (t, w) ∈ Ioo 0 1) (hDen : 0 < 1 - t * w)
    (hx₀ : 0 < x.1) (hxSep : 0 < capSep rho (t, w, x))
    (hx : depths (t, x) ∈ depthTriangle 1)
    (hMargin : 4 * t^2 * d^2 * J ≤ G / 2) :
    let dir := movingJointDirection rho (capAt rho (t, w)) w (t, x)
    contactHessian rho (t, w) (depths (t, x), dir) = contactInfimum rho (t, w) →
    let E (b : ℝ) := branchDisagreementEvent rho w (d^2 * b) dir t
    let Disk := {q : ℝ × ℝ | H * q.1^2 + D * q.2^2 ≤ R^2}
    let cap := (x.2 - x.1) / d
    let Ω := Disk ∩ {q | q.1 - q.2 ≤ cap}
    let sample (q : ℝ × ℝ) := d • q + x
    let energy (q : ℝ × ℝ) := normalizedReferenceExcess rho w (t, x, sample q) / d^2
    let g (q : ℝ × ℝ) := rotatedSeparation rho w (t, x, sample q)
    let c (q : ℝ × ℝ) := scaledRotatedMixed rho w (t, x, sample q) / d
    let U (q : ℝ × ℝ) := √((g q)^2 + 4 * t^4 * (d * c q)^2)
    let κ (q : ℝ × ℝ) := 2 * (c q)^2 / (U q + g q)
    let W (q : ℝ × ℝ) := 4 * |c q| / U q
    let F (qu : (ℝ × ℝ) × ℝ) := energy qu.1 - t^2 * κ qu.1 * (1 - qu.2^2)
    let shell := {qu : (ℝ × ℝ) × ℝ | qu.1 ∈ Ω ∧ b₁ ≤ F qu ∧ F qu < b₂}
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    ContinuousOn F (Disk ×ˢ univ) → ContinuousOn W Disk →
    (∀ b ∈ ({b₁, b₂} : Set ℝ), ∀ q β, (sample q, β) ∈ E b → q ∈ Disk) →
    (∀ q ∈ Disk, 0 < (sample q).1 ∧ t * ((sample q).1 + (sample q).2) < 1 ∧
      0 < capSep rho (t, w, sample q) ∧ G / 2 ≤ g q ∧ W q ≤ M ∧ b₂ - energy q ≤ J) →
    |(volume.real (E b₂) - volume.real (E b₁)) / (t * d^3) -
        (∫ z, shell.indicator (fun q => W q.1) z ∂volume.prod ν)| ≤
      2 * (2 * d^2 * J * t^2 / G) * M * volume.real Ω := by
  intro dir hOpt E Disk cap Ω sample energy g c U κ W F shell ν hF hW hSupp hData
  have h := cutoff_chart_compares_with_both_bounds hRho hRoot ht hd hH hD hR hM hG hJ hb
    hCap hDen hx₀ hxSep hx hMargin hOpt hF hW hSupp hData
  exact h.trans (min_le_right ..)


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
