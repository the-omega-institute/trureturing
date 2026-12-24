import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticRollingBound
open _root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticObstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℝ) (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ p x => 4*p-1+4*x+2*p*x^2) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -9) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ e x : ℝ, (1/4:ℝ)≤e → -8 ≤ V.readout () e x
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h (1/4) (-4) (by norm_num)
  change (-8:ℝ) ≤ -9 at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨1/4,0,-4,?_⟩
  change 4*(1/4:ℝ)-1+4*0+2*(1/4)*0^2 ≠ 4*(1/4)-1+4*(-4)+2*(1/4)*(-4)^2
  norm_num
def family : Registration arena (type_of% @_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticObstruction.quartic_rolling_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticObstruction.quartic_rolling_bound,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticObstruction.quartic_rolling_bound) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticObstruction.quartic_rolling_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticRollingBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x => 4*p-1+4*x+2*p*x^2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticRollingBound

