import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.PhaseRecovery
open _root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℂ, ℂ) (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ p x => 2*x*Complex.normSq p.1+(1-x^2)*(conj p.1*p.2).im) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (s : ℝ) (M D : ℂ),
    (conj M*((2*(s:ℂ))*M-Complex.I*(1-(s:ℂ)^2)*D)).re = V.readout () ⟨M,D⟩ s
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 1 1 0
  change (conj (1:ℂ)*((2*(1:ℂ))*1-Complex.I*(1-(1:ℂ)^2)*0)).re = 0 at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨⟨1,0⟩,0,1,?_⟩
  change 2*(0:ℝ)*Complex.normSq (1:ℂ)+(1-0^2)*(conj (1:ℂ)*0).im ≠
    2*(1:ℝ)*Complex.normSq (1:ℂ)+(1-1^2)*(conj (1:ℂ)*0).im
  norm_num
def family : Registration arena (type_of% @_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent.phase_recovery) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent.phase_recovery,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent.phase_recovery) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent.phase_recovery.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.PhaseRecovery.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x => 2*x*Complex.normSq p.1+(1-x^2)*(conj p.1*p.2).im) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual
    definition := none
    coordinates := #[1,2]
    readouts := #[{
      path := #["body","body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.PhaseRecovery

namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.QuadraticClose
open _root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ p x => (2*p.2.1+p.2.2^2)*x^2) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ s w A B : ℝ, w^2 ≤ A*s^2+B*s*w → w^2 ≤ V.readout () ⟨w,A,B⟩ s
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 0 0 1 0 (by norm_num)
  change (0:ℝ)^2 ≤ -1 at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨⟨0,1,0⟩,0,1,?_⟩
  change (2*(1:ℝ)+0^2)*0^2 ≠ (2*(1:ℝ)+0^2)*1^2
  norm_num
def family : Registration arena (type_of% @_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent.quadratic_close) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent.quadratic_close,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent.quadratic_close) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.LatitudeRankTwoDescent.quadratic_close.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.QuadraticClose.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x => (2*p.2.1+p.2.2^2)*x^2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual
    definition := none
    coordinates := #[1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeHalfResidual.QuadraticClose

