import D5.S0.Computability.WordNetwork.OutputCapacity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.OutputCapacity

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.OutputCapacity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev CountSignature := signature Unit (fun _ => Nat) (fun _ => Nat)

private def countActual : Realization CountSignature :=
  realize CountSignature (fun _ _ capacity => tapeCount capacity) (fun e => nomatch e)

private def countErased : Realization CountSignature :=
  realize CountSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem countDepends : ObservationalDependence CountSignature countActual := by
  intro role
  cases role
  exact ⟨(), 0, 1, by decide +kernel⟩

namespace TapeCount

private abbrev arena : Arena where
  signature := CountSignature
  Law R := ∀ capacity, Nat.card (BoundedTape capacity) = R.readout () () capacity

private theorem rejected : ¬ arena.Law countErased := by
  intro law
  have zero := law 0
  change Nat.card (BoundedTape 0) = 0 at zero
  rw [bounded_tape_card] at zero
  exact (by decide +kernel : tapeCount 0 ≠ 0) zero

def family : Registration arena (type_of% @bounded_tape_card) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@bounded_tape_card, countErased, rejected⟩
  sensitivity := sensitivity arena.Law countActual countErased rejected
  dependence := countDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bounded_tape_card) (Realization CountSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.OutputCapacity.bounded_tape_card.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.OutputCapacity.TapeCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CountSignature (fun _ _ n => tapeCount n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.OutputCapacity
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

end TapeCount

namespace DistinctOutputs

private abbrev arena : Arena where
  signature := CountSignature
  Law R := ∀ {Label Output : Type} [Finite Label]
      (capacity count : Nat) (terminal : Fin count → Label × BoundedTape capacity)
      (read : Label × BoundedTape capacity → Option Output) (value : Fin count → Output),
    Function.Injective value → (∀ i, read (terminal i) = some (value i)) →
      Nat.card (Set.range terminal) = count ∧
        count ≤ Nat.card Label * R.readout () () capacity

private def terminal (_ : Fin 1) : Unit × BoundedTape 0 :=
  ((), ⟨⟨[], []⟩, by simp [Tape.Valid, Tape.size]⟩)

private theorem rejected : ¬ arena.Law countErased := by
  intro law
  have impossible := @law Unit Unit inferInstance 0 1 terminal (fun _ => some ()) (fun _ => ())
    (fun i j _ => Subsingleton.elim i j) (fun _ => rfl)
  have lower := impossible.2
  change 1 ≤ Nat.card Unit * 0 at lower
  simp at lower

def family : Registration arena (type_of% @faithful_capacity) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@faithful_capacity, countErased, rejected⟩
  sensitivity := sensitivity arena.Law countActual countErased rejected
  dependence := countDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faithful_capacity) (Realization CountSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.OutputCapacity.faithful_capacity.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.OutputCapacity.DistinctOutputs.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CountSignature (fun _ _ n => tapeCount n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.OutputCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DistinctOutputs

namespace CanonicalPrefix

private abbrev PrefixSignature :=
  signature Unit (fun _ => Complexity.Tape) (fun _ => List Bool)

private def actual : Realization PrefixSignature :=
  realize PrefixSignature (fun _ _ tape => tape.output) (fun e => nomatch e)

private def erased : Realization PrefixSignature :=
  realize PrefixSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := PrefixSignature
  Law R := ∀ length capacity,
    (∀ bits : Fin length → Bool, ∃ tape : Complexity.Tape,
      R.readout () () tape = List.ofFn bits ∧ tape.size ≤ capacity) ↔ length ≤ capacity

private theorem rejected : ¬ arena.Law erased := by
  intro law
  obtain ⟨tape, empty, _⟩ := (law 1 1).mpr (Nat.le_refl _) (fun _ => true)
  change ([] : List Bool) = List.ofFn (fun _ : Fin 1 => true) at empty
  exact (by decide +kernel : ([] : List Bool) ≠ List.ofFn (fun _ : Fin 1 => true)) empty

private theorem depends : ObservationalDependence PrefixSignature actual := by
  intro role
  cases role
  exact ⟨(), Complexity.Tape.ofInput [], Complexity.Tape.ofInput [true], by decide +kernel⟩

def family : Registration arena (type_of% @canonical_bit_capacity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_bit_capacity, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_bit_capacity) (Realization PrefixSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.OutputCapacity.canonical_bit_capacity.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.OutputCapacity.CanonicalPrefix.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PrefixSignature (fun _ _ tape => tape.output) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.OutputCapacity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CanonicalPrefix

end
end Reg.D5.S0.Computability.WordNetwork.OutputCapacity
