import D5.S0.Computability.WordNetwork.BiTagIndexedRuns
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagIndexedRuns

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagIndexedRuns
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace Pop

private abbrev Result := Option (Word × List Word)
private abbrev readoutSignature := signature Unit (fun _ => Cursor) (fun _ => Result)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ c => c.pop.map fun out => (out.1, out.2.expand)) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law r := ∀ c : Cursor, r.readout () () c = c.expand.head?.map (fun word => (word, c.expand.tail))

private def empty : Cursor := ⟨[], ⟨0, Fin.elim0⟩, 0⟩
private def blank : Cursor := ⟨[⟨0, 0⟩], ⟨0, Fin.elim0⟩, 0⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have eq := law blank
  change none = (some (0, []) : Result) at eq
  cases eq

private theorem observes : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), empty, blank, ?_⟩
  intro same
  change none = (some (0, []) : Result) at same
  cases same

def family : Registration arena (type_of% @Cursor.expand_pop) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨Cursor.expand_pop, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := observes

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Cursor.expand_pop) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagIndexedRuns.Cursor.expand_pop.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagIndexedRuns.Pop.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ c => c.pop.map fun out => (out.1, out.2.expand))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagIndexedRuns
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pop

namespace Prefix

private abbrev readoutSignature := signature Unit (fun _ => Nat) (fun _ => List Word)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ q => (rulePrefix q).expand) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law r := ∀ q : Nat, r.readout () () q =
    (([BiTagInput.sep, BiTagInput.sep].intercalate
      ((List.finRange q).reverse.map BiTagInput.aRule) ++
      [BiTagInput.sep, BiTagInput.sep, BiTagInput.sep]).reverse.map encodeCell)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have eq := law 0
  change [] = ([3, 3, 3] : List Word) at eq
  cases eq

private theorem observes : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  intro same
  have lengths := congrArg List.length same
  change 3 = 11 at lengths
  exact (by decide : (3 : Nat) ≠ 11) lengths

def family : Registration arena (type_of% @expand_rulePrefix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨expand_rulePrefix, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := observes

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@expand_rulePrefix) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagIndexedRuns.expand_rulePrefix.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagIndexedRuns.Prefix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ q => (rulePrefix q).expand) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagIndexedRuns
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Prefix

end

end Reg.D5.S0.Computability.WordNetwork.BiTagIndexedRuns
