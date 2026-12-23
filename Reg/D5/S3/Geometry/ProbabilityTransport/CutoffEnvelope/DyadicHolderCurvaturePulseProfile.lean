import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.DyadicHolderCurvaturePulseProfile
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the cluster interval of the dyadic pulse profile. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.DyadicHolderCurvaturePulseProfile

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope.DyadicHolderPulse
open Filter LeanInformationAudit MeasureTheory Set
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev intervalSignature : Signature :=
  signature ℝ (fun _ => ℝ) (fun _ => Set ℝ)

private def actual : Realization intervalSignature :=
  realize intervalSignature (fun _ l u => Icc l u) (fun e => nomatch e)

private def rejected : Realization intervalSignature :=
  realize intervalSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := intervalSignature
  Law R := ∀ {l u α : ℝ}, 0 ≤ l → l ≤ 1 / 4 → 1 / 4 ≤ u → 0 < α → α < 1 →
    ∃ g k : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧ (∀ t > 0, 0 < g t) ∧
      (∀ t, g t = 4 * t * k t) ∧ (∀ t, k t ∈ Icc l u) ∧
      (∀ t > 0, |(∫ x in 0..t, g x) - t ^ 2 / 2| ≤ ((2 * u) * (4 / 3) * (8 / 7 : ℝ) ^ 2 * (8 / 7 : ℝ) ^ (α⁻¹ - 1)) * t ^ (1 + α⁻¹)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |g x - g y| ≤ (1 + 32 * u * (8 : ℝ) ^ α) * |x - y| ^ α) ∧
      {z | MapClusterPt z (𝓝[>] (0 : ℝ)) k} = R.readout () l u

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨g, k, _, _, _, _, hk, _, _, hempty⟩ :=
    h (l := 0) (u := 1 / 4) (α := 1 / 2) le_rfl (by norm_num) le_rfl
      (by norm_num) (by norm_num)
  have hbL : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) k :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun t => (hk t).1)
  have hbU : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) k :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun t => (hk t).2)
  have hpoint : limsup k (𝓝[>] (0 : ℝ)) ∈ {z | MapClusterPt z (𝓝[>] (0 : ℝ)) k} :=
    MapClusterPt.limsup hbL.isCobounded_le hbU
  change _ = (∅ : Set ℝ) at hempty
  rwa [hempty] at hpoint


private theorem dependence : ObservationalDependence intervalSignature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change Icc (0 : ℝ) 0 ≠ Icc 0 1
  intro h
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [← h] at h₁
  exact not_le_of_gt zero_lt_one h₁.2

def family : Registration arena (type_of% @dyadic_holder_curvature_pulse_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dyadic_holder_curvature_pulse_profile, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dyadic_holder_curvature_pulse_profile) (Realization intervalSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.DyadicHolderPulse.dyadic_holder_curvature_pulse_profile.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.DyadicHolderCurvaturePulseProfile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intervalSignature (fun _ l u => Icc l u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.DyadicHolderCurvaturePulseProfile
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.DyadicHolderCurvaturePulseProfile
