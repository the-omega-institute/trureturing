import D5.S3.Analytic.Probability.StrictQuantileCoupling
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open D5.S3.Analytic.Probability.StrictQuantileCoupling
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit MeasureTheory Set

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.Probability.StrictQuantileCoupling

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Measure (ℝ × ℝ)) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ π => (π.map Prod.fst).quantile) (fun e => nomatch e)

private def altered : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private def quantileLaw (R : Realization signature) : Prop :=
  ∀ (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (_horder : ∀ᵐ p ∂π, p.1 < p.2),
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      R.readout () () π u < (π.map Prod.snd).quantile u

private abbrev arena : Arena := ⟨signature, quantileLaw⟩

private theorem quantile_dirac_at (x u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (Measure.dirac x).quantile u = x := by
  classical
  refine le_antisymm ((Measure.quantile_le_iff hu).2 ?_) ?_
  · simpa [Measure.dirac_apply] using hu.2.le
  · by_contra! h
    have hmass := (Measure.quantile_le_iff hu).1 (le_refl ((Measure.dirac x).quantile u))
    have hnot : x ∉ Iic ((Measure.dirac x).quantile u) := h.not_ge
    rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem hnot, ENNReal.toReal_zero]
      at hmass
    exact hu.1.not_ge hmass

private theorem altered_fails : ¬ arena.Law altered := by
  intro law
  let π : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (1 : ℝ))
  have : IsProbabilityMeasure π := Measure.dirac.isProbabilityMeasure
  have horder : ∀ᵐ p ∂π, p.1 < p.2 := by
    simp [π]
  have impossible := law π horder
  change ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), (1 : ℝ) < (π.map Prod.snd).quantile u
    at impossible
  have hs : π.map Prod.snd = Measure.dirac (1 : ℝ) := Measure.map_dirac' measurable_snd _
  rw [hs] at impossible
  have hfalse : ∀ᵐ _u ∂volume.restrict (Ioo (0 : ℝ) 1), False := by
    filter_upwards [impossible, ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu hm
    rw [quantile_dirac_at 1 u hm] at hu
    exact (lt_irrefl (1 : ℝ)) hu
  have hzero : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
  rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hzero
  norm_num at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Measure.dirac ((0 : ℝ), (1 : ℝ)), Measure.dirac ((1 : ℝ), (2 : ℝ)), ?_⟩
  intro heq
  have h := congrFun heq (1 / 2 : ℝ)
  change ((Measure.dirac ((0 : ℝ), (1 : ℝ))).map Prod.fst).quantile (1 / 2) =
    ((Measure.dirac ((1 : ℝ), (2 : ℝ))).map Prod.fst).quantile (1 / 2) at h
  have hrank : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  simp only [Measure.map_dirac' measurable_fst, quantile_dirac_at _ _ hrank] at h
  norm_num at h

def source : Registration arena (type_of% @quantile_strict_ae) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quantile_strict_ae, altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quantile_strict_ae) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Probability.StrictQuantileCoupling.quantile_strict_ae.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Probability.StrictQuantileCoupling.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ π => (π.map Prod.fst).quantile) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.StrictQuantileCoupling
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Probability.StrictQuantileCoupling
