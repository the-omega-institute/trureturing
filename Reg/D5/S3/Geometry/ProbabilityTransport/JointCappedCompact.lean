import D5.S3.Geometry.ProbabilityTransport.JointCappedCompact
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The relaxed readout bound detects a change of tolerance even at zero mass. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCompact

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedCompact
open LeanInformationAudit
open Set MeasureTheory
open scoped ENNReal

noncomputable section

private abbrev BoundSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BoundSignature :=
  realize BoundSignature (fun _ _ bound => bound) (fun a => nomatch a)

private def rejected : Realization BoundSignature :=
  realize BoundSignature (fun _ _ _ => -1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BoundSignature
  Law O := ∀ (Q : Measure ℝ) [IsFiniteMeasure Q] (F h : ℝ → ℝ) (rho bound : ℝ)
    (_ : IsCompact Q.support) (_ : ContinuousOn F Q.support) (_ : 0 ≤ᵐ[Q] h),
    (∀ u : ℝ → ℝ, Integrable u Q → Integrable (fun t => t * u t) Q →
      Integrable (fun t => F t * u t) Q → (∫ t, u t ∂Q) = 0 →
      (∫ t, t * u t ∂Q) = 0 → (∀ᵐ t ∂Q, 0 ≤ h t + u t) →
      (∫ t, |u t| ∂Q) ≤ rho → (∫ t, F t * u t ∂Q) ≤ bound) ↔
    (∀ P N : Measure ℝ, IsFiniteMeasure P → IsFiniteMeasure N →
      (∀ᵐ t ∂P, t ∈ Q.support) → N ≤ Q.withDensity (fun t => ENNReal.ofReal (h t)) →
      P univ = N univ → (P.real univ ≤ rho / 2) →
      (∫ t : ℝ, t ∂P) = (∫ t : ℝ, t ∂N) →
      (∫ t, F t ∂P) - (∫ t, F t ∂N) ≤ O.readout () () bound)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hK : IsCompact (0 : Measure ℝ).support := by simp [Measure.support_zero]
  have hzero : 0 ≤ᵐ[(0 : Measure ℝ)] (fun _ => (0 : ℝ)) := Filter.Eventually.of_forall (fun _ => le_rfl)
  have scale := law (0 : Measure ℝ) (fun _ => 0) (fun _ => 0) 0 0 hK continuousOn_const hzero
  have hR := scale.mp (fun _ _ _ _ _ _ _ _ => by simp)
  have bad := hR 0 0 inferInstance inferInstance (by simp) (by simp)
    rfl (by simp [Measure.real]) (by simp)
  change (∫ t : ℝ, (0 : ℝ) ∂(0 : Measure ℝ)) -
    (∫ t : ℝ, (0 : ℝ) ∂(0 : Measure ℝ)) ≤ -1 at bad
  norm_num at bad

def family : Registration arena (type_of% @capped_readout_bound_iff_relaxed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@capped_readout_bound_iff_relaxed, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@capped_readout_bound_iff_relaxed) (Realization BoundSignature) Unit Unit where
  unitName := `CostTransport.JointCappedCompact.capped_readout_bound_iff_relaxed.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCompact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BoundSignature (fun _ _ bound => bound) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedCompact
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCompact
