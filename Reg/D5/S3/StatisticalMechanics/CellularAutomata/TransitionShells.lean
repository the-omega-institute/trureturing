import D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells

open _root_.D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BinaryFrames

private abbrev readoutSignature : Signature :=
  signature Nat (fun n => Frame n × Frame n) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ p => hammingDist p.1 p.2) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ (n r : Nat),
    Nat.card {p : Frame n × Frame n // R.readout () n p = r} = 2 ^ n * n.choose r

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let : IsEmpty {p : Frame 1 × Frame 1 // erased.readout () 1 p = 1} :=
    ⟨fun p => Nat.zero_ne_one p.property⟩
  have witness := h 1 1
  change Nat.card {p : Frame 1 × Frame 1 // erased.readout () 1 p = 1} = 2 at witness
  rw [Nat.card_of_isEmpty] at witness
  exact (by decide : (0 : Nat) ≠ 2) witness

private theorem actual_dependence : ObservationalDependence readoutSignature actual := by
  rintro ⟨⟩
  exact ⟨1, (fun _ => 0, fun _ => 0), (fun _ => 0, fun _ => 1), by decide +kernel⟩

def family : Registration arena (type_of% transition_shell_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨transition_shell_card, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    transition_shell_card (Realization readoutSignature) Unit Unit where
  unitName :=
    `D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells.transition_shell_card.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells.BinaryFrames.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end BinaryFrames

namespace PackedFrames

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Fin 64) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ => packedTransitionWeight) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ r : Nat,
    Nat.card {w : Fin 64 // R.readout () () w = r} = 8 * (3 : Nat).choose r

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let : IsEmpty {w : Fin 64 // erased.readout () () w = 1} :=
    ⟨fun w => Nat.zero_ne_one w.property⟩
  have witness := h 1
  change Nat.card {w : Fin 64 // erased.readout () () w = 1} = 24 at witness
  rw [Nat.card_of_isEmpty] at witness
  exact (by decide : (0 : Nat) ≠ 24) witness

private theorem actual_dependence : ObservationalDependence readoutSignature actual := by
  rintro ⟨⟩
  exact ⟨(), 0, 42, by decide +kernel⟩

def family : Registration arena (type_of% packed_transition_shell_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨packed_transition_shell_card, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    packed_transition_shell_card (Realization readoutSignature) Unit Unit where
  unitName :=
    `D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells.packed_transition_shell_card.__information_unit
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells.PackedFrames.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end PackedFrames

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells
