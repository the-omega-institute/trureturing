import D5.S3.Quantum.Recovery.Projection.TightCompanionParity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Quantum.Recovery.Projection.TightCompanionParity.EvenRootProduct
open _root_.D5.S3.Quantum.Recovery.Projection.TightCompanionParity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ p x => (x+p.1)*(x+p.2.1)*(x+p.2.2.1)*(x+p.2.2.2)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ a b c d x : ℝ, a+b+c+d=0 → a^3+b^3+c^3+d^3=0 →
    (x-a)*(x-b)*(x-c)*(x-d) = V.readout () ⟨a,b,c,d⟩ x
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 1 (-1) 2 (-2) 0 (by norm_num) (by norm_num)
  change (0-1:ℝ)*(0-(-1))*(0-2)*(0-(-2))=0 at hc
  norm_num at hc
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨⟨1,-1,2,-2⟩,0,1,?_⟩
  change (0+1:ℝ)*(0+(-1))*(0+2)*(0+(-2)) ≠
    (1+1)*(1+(-1))*(1+2)*(1+(-2))
  norm_num
def family : Registration arena (type_of% @_root_.D5.S3.Quantum.Recovery.Projection.TightCompanionParity.cubic_trace_even_root_product) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S3.Quantum.Recovery.Projection.TightCompanionParity.cubic_trace_even_root_product,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.Quantum.Recovery.Projection.TightCompanionParity.cubic_trace_even_root_product) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Projection.TightCompanionParity.cubic_trace_even_root_product.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Projection.TightCompanionParity.EvenRootProduct.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x => (x+p.1)*(x+p.2.1)*(x+p.2.2.1)*(x+p.2.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Projection.TightCompanionParity
    definition := none
    coordinates := #[0,1,2,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.Recovery.Projection.TightCompanionParity.EvenRootProduct
