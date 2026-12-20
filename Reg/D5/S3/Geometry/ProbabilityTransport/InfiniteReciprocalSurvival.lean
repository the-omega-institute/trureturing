import D5.S3.Geometry.ProbabilityTransport.InfiniteReciprocalSurvival
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The signed deficit must be bounded by the requested uniform tolerance. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.InfiniteReciprocalSurvival

open _root_.CostTransport.InfiniteReciprocalSurvival
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

private abbrev ToleranceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a)

private def rejected : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ _ => -1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := ToleranceSignature
  Law O := ∀
      (P Q : Measure ℝ) (h g : ℝ → ℝ) (_hh : Measurable h)
      (_hi : Integrable h P) (_hg : Integrable g Q) {c : ℝ} (_hc : 0 < c)
      (_hP : ∀ᵐ w ∂P, (0 < w ∧ w ≤ c) ∧ 0 ≤ h w)
      (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hInf : (P.withDensity fun w => ENNReal.ofReal (h w / w)) univ = ∞)
      (_hb : 0 < ∫ w, w⁻¹ * g w ∂Q)
      (_hmass : (∫ w, h w ∂P) = (∫ w, g w ∂Q)),
      let ρ := P.withDensity (fun w => ENNReal.ofReal (h w / w))
      let b := ∫ w, w⁻¹ * g w ∂Q
      ∃ q ∈ Ioc 0 c,
        ρ (Ioi q) ≤ ENNReal.ofReal b ∧ ENNReal.ofReal b ≤ ρ (Ici q) ∧
        (∀ t ∈ Icc 0 c,
          correction Q g t - correction P h t ≤ correction Q g q - correction P h q) ∧
        ∀ ε : ℝ, (∀ t ≥ 0, |correction Q g t - correction P h t| ≤ ε) ↔
          (correction Q g q - correction P h q ≤ O.readout () () ε ∧ ∀ t ≥ c, |correction Q g t| ≤ ε)

private theorem divergent_uniform_weight :
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun w => ENNReal.ofReal ((1 : ℝ) / w))) univ = ∞ := by
  by_contra h
  let P := volume.restrict (Ioo (0 : ℝ) 1)
  change (P.withDensity fun w => ENNReal.ofReal ((1 : ℝ) / w)) univ ≠ ∞ at h
  have hlt : (∫⁻ w, ENNReal.ofReal ((1 : ℝ) / w) ∂P) < ∞ := by
    apply lt_top_iff_ne_top.mpr
    simpa [withDensity_apply _ MeasurableSet.univ] using h
  have hpos : ∀ᵐ w ∂P, 0 < w :=
    (ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo).mono fun _ hw => hw.1
  have hI : Integrable (fun w : ℝ => w⁻¹) P := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    change (∫⁻ w, ‖w⁻¹‖ₑ ∂P) < ∞
    convert hlt using 1
    apply lintegral_congr_ae
    filter_upwards [hpos] with w hw
    simp [one_div, Real.enorm_of_nonneg (inv_nonneg.mpr hw.le)]
  have hr : IntegrableOn (fun w : ℝ => w ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) := by
    simpa [P, IntegrableOn, Real.rpow_neg_one] using hI
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hr)

private theorem unit_read_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ w ∂μ, 0 < w) {t : ℝ} (ht : 0 ≤ t) :
    correction μ (fun _ => 1) t ∈ Icc (0 : ℝ) 1 := by
  have hmeas : Measurable (fun w : ℝ => max (1 - t / w) 0) :=
    (measurable_const.sub (measurable_const.div measurable_id)).max measurable_const
  have hle : ∀ᵐ w ∂μ, max (1 - t / w) 0 ≤ 1 :=
    hs.mono fun w hw => max_le (by linarith [div_nonneg ht hw.le]) zero_le_one
  have hi : Integrable (fun w : ℝ => max (1 - t / w) 0) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1
      (hle.mono fun _ hw => by rwa [Real.norm_of_nonneg (le_max_right _ _)])
  unfold correction
  simp only [one_mul]
  exact ⟨integral_nonneg fun _ => le_max_right _ _,
    (integral_mono_ae hi (integrable_const (1 : ℝ)) hle).trans_eq (by simp)⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let P := volume.restrict (Ioo (0 : ℝ) 1)
  let Q := Measure.dirac (1 : ℝ)
  let : IsProbabilityMeasure P := ⟨by simp [P, Measure.restrict_apply MeasurableSet.univ]⟩
  have hP : ∀ᵐ w ∂P, (0 < w ∧ w ≤ 1) ∧ (0 : ℝ) ≤ 1 :=
    (ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo).mono
      fun _ hw => ⟨⟨hw.1, hw.2.le⟩, zero_le_one⟩
  have hQ : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := by simp [Q, ae_dirac_eq]
  have hb : 0 < ∫ w, w⁻¹ * (1 : ℝ) ∂Q := by simp [Q]
  have hmass : (∫ _w, (1 : ℝ) ∂P) = ∫ _w, (1 : ℝ) ∂Q := by simp
  obtain ⟨q, hq, _, _, hmax, htest⟩ := law P Q (fun _ => 1) (fun _ => 1)
      measurable_const (integrable_const _) (integrable_const _) (c := 1)
      zero_lt_one hP hQ divergent_uniform_weight hb hmass
  have h0 := hmax 0 ⟨le_rfl, zero_le_one⟩
  have hn : 0 ≤ correction Q (fun _ => 1) q - correction P (fun _ => 1) q := by
    simpa [correction] using h0
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      |correction Q (fun _ => 1) t - correction P (fun _ => 1) t| ≤ 1 := by
    have hp := unit_read_bounds P (hP.mono fun _ hw => hw.1.1) ht
    have hq := unit_read_bounds Q (hQ.mono fun _ hw => zero_lt_one.trans_le hw) ht
    exact abs_le.mpr ⟨by linarith [hq.1, hp.2], by linarith [hp.1, hq.2]⟩
  have hneg := ((htest 1).mp hbound).1
  change correction Q (fun _ => 1) q - correction P (fun _ => 1) q ≤ -1 at hneg
  linarith

def family : Registration arena (type_of% @infinite_weighted_survival_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@infinite_weighted_survival_threshold, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@infinite_weighted_survival_threshold) (Realization ToleranceSignature) Unit Unit where
  unitName := `CostTransport.InfiniteReciprocalSurvival.infinite_weighted_survival_threshold.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.InfiniteReciprocalSurvival.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.InfiniteReciprocalSurvival
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.InfiniteReciprocalSurvival
