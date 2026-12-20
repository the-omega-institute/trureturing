import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S0.Computability.LogicalLutWiring

namespace Reg.D5.S0.Computability.LogicalLutWiring

open _root_.LogicalLutWiring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature (Fin 64)
  (fun _ => Word) (fun _ => Bool)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let read := R.readout ()
    ∀ (m : Fin 64) (wires : List Word) (gates : List Gate),
      (evaluateWith (fun a b => ~~~(a &&& b)) 0 wires gates).map (read m) =
        evaluateWith (fun a b => !(a && b)) false (wires.map (read m)) gates

private def actual : Realization signature :=
  realize signature (fun _ m word => selectLUT word m) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have witness := law 0 [0] [(0, 0)]
  change [false, false] = [false, true] at witness
  contradiction

def family : Registration arena (type_of% evaluation_at_address) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨evaluation_at_address, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased erased_fails
  dependence := by
    intro _
    refine ⟨0, 0, 1, ?_⟩
    change selectLUT 0 0 ≠ selectLUT 1 0
    decide

noncomputable def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      evaluation_at_address (Realization signature) Unit Unit where
  unitName := `LogicalLutWiring.evaluation_at_address.__information_unit
  realizationName := `Reg.D5.S0.Computability.LogicalLutWiring.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m word => selectLUT word m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.LogicalLutWiring
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["value", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.LogicalLutWiring
