import D5.S0.Rewriting.TypedSKSharedRoot
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKSharedRoot

open _root_.Complexity.StackMachine
open _root_.D5.S0.Rewriting.TypedSKSharedRoot
open _root_.D5.S0.Rewriting.TypedSKRootRewrite (Subtree Redex)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Redex) (fun _ => Nat → Option Position)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ r => observe r)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (r : Redex), Segment r (O.readout () () r)

private def atom : Subtree := ⟨[false, false, false, false], 1, .leaf false 0⟩
private def variableTree : Subtree := ⟨[false, true, false, false], 1, .leaf true 0⟩

private def sample (tail : Word) : Redex :=
  .k [] variableTree variableTree atom atom tail

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := (law (sample [])).2.1
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), sample [], sample [false], ?_⟩
  dsimp only [actual, realize]
  intro bad
  have same := congrFun bad 0
  change some (start (sample [])) = some (start (sample [false])) at same
  have lengths := congrArg (fun p : Position => (p.2 0).length) (Option.some.inj same)
  change 25 = 26 at lengths
  cases lengths

def family : Registration arena (type_of% @segment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@segment, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@segment) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSharedRoot.segment.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSharedRoot.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ _ r => observe r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSharedRoot
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Rewriting.TypedSKSharedRoot
