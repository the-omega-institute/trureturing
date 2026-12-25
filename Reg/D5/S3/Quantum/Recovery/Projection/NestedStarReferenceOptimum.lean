import D5.S3.Quantum.Recovery.Projection.NestedStarReferenceOptimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.Projection.NestedStarReferenceOptimum.ResidualChart
open _root_.NestedStarReferenceOptimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev Params := Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ w z => w.2.1*w.2.2.2*z^2+
    (w.1*w.2.2.2+w.2.1*w.2.2.1-1)*z+w.1*w.2.2.1) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ x0 x1 y0 y1 z : ℝ, 0≤z →
    (1+z)^2*residual x0 x1 y0 y1 (z/(1+z)) =
      V.readout () ⟨x0, x1, y0, y1⟩ z
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 1 1 1 1 0 (by norm_num)
  change (1+(0:ℝ))^2*residual 1 1 1 1 (0/(1+0))=0 at hc
  rw [residual_chart 1 1 1 1 0 (by norm_num)] at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨⟨1,1,1,1⟩,0,1,?_⟩
  change (1:ℝ)*1*0^2+(1*1+1*1-1)*0+1*1 ≠
    1*1*1^2+(1*1+1*1-1)*1+1*1
  norm_num
def family : Registration arena (type_of% @_root_.NestedStarReferenceOptimum.residual_chart) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.NestedStarReferenceOptimum.residual_chart,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.NestedStarReferenceOptimum.residual_chart) (Realization sig) Unit Unit where
  unitName := `NestedStarReferenceOptimum.residual_chart.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.NestedStarReferenceOptimum.ResidualChart.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ w z => w.2.1*w.2.2.2*z^2+
    (w.1*w.2.2.2+w.2.1*w.2.2.1-1)*z+w.1*w.2.2.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.NestedStarReferenceOptimum
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.NestedStarReferenceOptimum.ResidualChart
