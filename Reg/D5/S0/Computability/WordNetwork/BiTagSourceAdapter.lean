import D5.S0.Computability.WordNetwork.BiTagSourceAdapter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagSourceAdapter

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagClockwise
open _root_.D5.S0.Computability.WordNetwork.BiTagSourceAdapter
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private def sampleTable : Table 1 0 := fun _ a => .one a (terminal 0)

private def first : Config 1 0 := ⟨0, 0, []⟩

private def last : Config 1 0 := ⟨terminal 0, 0, []⟩

namespace Rules

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Nat)
    (fun p => BiTagInput.Input p.1 (p.2 + 2))
    (fun p => TagWord p.1 (p.2 + 2) ⊕ BiTagInput.Input p.1 (p.2 + 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ input => BiTagSource.sourceStep input) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ input => .inr input) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {q n : Nat} (table : Table q n),
    BiTagClockwise.Rules table (fun input => R.readout () ⟨q, n⟩ input)

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have impossible := (law sampleTable).halt 0 []
  cases impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨1, 0⟩, encode sampleTable first, encode sampleTable last, ?_⟩
  intro same
  change BiTagSource.sourceStep (encode sampleTable first) =
    BiTagSource.sourceStep (encode sampleTable last) at same
  have working := (source_rules sampleTable).produce 0 0 []
  have terminalStep := (source_rules sampleTable).halt 0 []
  change BiTagSource.sourceStep (encode sampleTable first) =
    .inr (emitted sampleTable [] (sampleTable 0 0)) at working
  change BiTagSource.sourceStep (encode sampleTable last) = .inl ([], terminal 0, [0])
    at terminalStep
  rw [working, terminalStep] at same
  cases same

def family : Registration arena (type_of% @source_rules) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@source_rules, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_rules) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSourceAdapter.source_rules.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSourceAdapter.Rules.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ input => BiTagSource.sourceStep input)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSourceAdapter
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rules

namespace Admitted

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Nat, Nat) (fun _ => List Complexity.Symbol)
    (fun p => Option (BiTagSource.Dataword p.1 (p.2 + 2)))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p right => BiTagSource.decodeRight p.1 (p.2 + 2) right)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {q n : Nat} (table : Table q n) (c : Config q n),
    2 ≤ n + 2 ∧ (encode table c).afterTag ≠ [] ∧
    BiTagSource.loadInitial (encode table c) = some (BiTagInput.load (encode table c)) ∧
    R.readout () ⟨q, n⟩ (BiTagInput.load (encode table c)).tape.right =
      some ([], c.state, c.ring)

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have impossible := (law sampleTable first).2.2.2
  cases impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let right := (BiTagInput.load (encode sampleTable first)).tape.right
  refine ⟨⟨1, 0⟩, [], right, ?_⟩
  intro same
  change none = BiTagSource.decodeRight 1 2 right at same
  have observed := (admitted_input sampleTable first).2.2.2
  cases same.trans observed

def family : Registration arena (type_of% @admitted_input) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@admitted_input, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@admitted_input) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSourceAdapter.admitted_input.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSourceAdapter.Admitted.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p right => BiTagSource.decodeRight p.1 (p.2 + 2) right)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSourceAdapter
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Admitted

end

end Reg.D5.S0.Computability.WordNetwork.BiTagSourceAdapter
