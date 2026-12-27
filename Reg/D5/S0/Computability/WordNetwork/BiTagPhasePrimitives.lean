import D5.S0.Computability.WordNetwork.BiTagPhasePrimitives
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private def halted : Configuration := ⟨5, ⟨[], []⟩⟩

namespace PhaseReadouts

private def inputAtTag (tag : Fin 2) : Input 1 2 :=
  ⟨fun _ _ => .one 0 1, [], tag, [0], Or.inr (by simp), 0⟩

def workingInput : Input 1 2 := inputAtTag 0

def terminalInput : Input 1 2 := inputAtTag 1

abbrev runSignature : Signature :=
  signature Configuration (fun _ => Nat) (fun _ => Option (Bool × Complexity.Tape))

def runActual : Realization runSignature :=
  realize runSignature (fun _ c fuel => Complexity.run biTagReference fuel c) (fun e => nomatch e)

def runAbsent : Realization runSignature :=
  realize runSignature (fun _ _ _ => none) (fun e => nomatch e)

theorem runDepends : ObservationalDependence runSignature runActual := by
  intro role
  cases role
  refine ⟨halted, 0, 1, ?_⟩
  intro same
  change (none : Option (Bool × Complexity.Tape)) = some (true, ⟨[], []⟩) at same
  cases same

abbrev moveSignature : Signature :=
  signature Configuration (fun _ => Nat) (fun _ => Option Configuration)

def moveActual : Realization moveSignature :=
  realize moveSignature (fun _ c fuel => afterMoves fuel c) (fun e => nomatch e)

def moveAbsent : Realization moveSignature :=
  realize moveSignature (fun _ _ _ => none) (fun e => nomatch e)

theorem moveDepends : ObservationalDependence moveSignature moveActual := by
  intro role
  cases role
  refine ⟨halted, 0, 1, ?_⟩
  intro same
  change (some halted : Option Configuration) = none at same
  cases same

end PhaseReadouts

open PhaseReadouts

namespace RunAfterMoves

private abbrev arena : Arena where
  signature := runSignature
  Law R := ∀ {n : Nat} {c next : Configuration} (fuel : Nat)
    (h : afterMoves n c = some next),
    R.readout () c (n + fuel) = Complexity.run biTagReference fuel next

private theorem absent_fails : ¬ arena.Law runAbsent := by
  intro law
  have impossible : (none : Option (Bool × Complexity.Tape)) = some (true, ⟨[], []⟩) :=
    law (n := 0) (c := halted) (next := halted) 1 rfl
  cases impossible

def family : Registration arena (type_of% @run_after_moves) where
  actual := runActual
  bridge := Iff.rfl
  variation := ⟨@run_after_moves, runAbsent, absent_fails⟩
  sensitivity := sensitivity arena.Law runActual runAbsent absent_fails
  dependence := runDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_after_moves) (Realization runSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.run_after_moves.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RunAfterMoves.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize runSignature
    (fun _ c fuel => Complexity.run biTagReference fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhasePrimitives
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunAfterMoves

namespace LoadSynchronized

private abbrev loadSignature : Signature :=
  signature (Σ _ : Nat, Nat) (fun sizes => Input sizes.1 sizes.2) (fun _ => Configuration)

private def actual : Realization loadSignature :=
  realize loadSignature (fun _ _ p => load p) (fun e => nomatch e)

private def replaced : Realization loadSignature :=
  realize loadSignature (fun _ _ _ => halted) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := loadSignature
  Law R := ∀ {q h : Nat} (p : Input q h), Synchronized p (R.readout () ⟨q, h⟩ p)

private theorem replacement_fails : ¬ arena.Law replaced := by
  intro law
  obtain ⟨_, _, _, related⟩ := law terminalInput
  change halted.state = biTagReference.start ∧ _ at related
  have impossible : (5 : Fin 6) = 0 := related.1
  exact (by decide : (5 : Fin 6) ≠ 0) impossible

private theorem depends : ObservationalDependence loadSignature actual := by
  intro role
  cases role
  refine ⟨⟨1, 2⟩, terminalInput, workingInput, ?_⟩
  intro same
  have lengths := congrArg (fun c : Configuration => c.tape.right.length) same
  change (35 : Nat) = 13 at lengths
  omega

def family : Registration arena (type_of% @load_synchronized) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@load_synchronized, replaced, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual replaced replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@load_synchronized) (Realization loadSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.load_synchronized.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.LoadSynchronized.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize loadSignature
    (fun _ _ p => load p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhasePrimitives
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LoadSynchronized

namespace AfterMovesAdd

private abbrev arena : Arena where
  signature := moveSignature
  Law R := ∀ {m n : Nat} {c middle last : Configuration},
    afterMoves m c = some middle → afterMoves n middle = some last →
      R.readout () c (m + n) = some last

private theorem replacement_fails : ¬ arena.Law moveAbsent := by
  intro law
  have impossible : (none : Option Configuration) = some halted :=
    law (m := 0) (n := 0) (c := halted) (middle := halted) (last := halted) rfl rfl
  cases impossible

def family : Registration arena (type_of% @afterMoves_add) where
  actual := moveActual
  bridge := Iff.rfl
  variation := ⟨@afterMoves_add, moveAbsent, replacement_fails⟩
  sensitivity := sensitivity arena.Law moveActual moveAbsent replacement_fails
  dependence := moveDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@afterMoves_add) (Realization moveSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.afterMoves_add.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.AfterMovesAdd.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize moveSignature
    (fun _ c fuel => afterMoves fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhasePrimitives
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AfterMovesAdd

namespace RunNoneBefore

private def replaced : Realization runSignature :=
  realize runSignature (fun _ _ _ => some (true, ⟨[], []⟩)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := runSignature
  Law R := ∀ {n fuel : Nat} {c next : Configuration},
    afterMoves n c = some next → fuel ≤ n → R.readout () c fuel = none

private theorem replacement_fails : ¬ arena.Law replaced := by
  intro law
  have impossible : (some (true, ⟨[], []⟩) : Option (Bool × Complexity.Tape)) = none :=
    law (n := 0) (fuel := 0) (c := halted) (next := halted) rfl (Nat.le_refl _)
  cases impossible

def family : Registration arena (type_of% @run_none_before) where
  actual := runActual
  bridge := Iff.rfl
  variation := ⟨@run_none_before, replaced, replacement_fails⟩
  sensitivity := sensitivity arena.Law runActual replaced replacement_fails
  dependence := runDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_none_before) (Realization runSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.run_none_before.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.RunNoneBefore.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize runSignature
    (fun _ c fuel => Complexity.run biTagReference fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhasePrimitives
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RunNoneBefore

namespace AfterMovesEquivalent

private abbrev arena : Arena where
  signature := moveSignature
  Law R := ∀ {n : Nat} {a b c : Configuration},
    ConfigEquivalent a b → afterMoves n a = some c →
      ∃ d, R.readout () b n = some d ∧ ConfigEquivalent c d

private theorem replacement_fails : ¬ arena.Law moveAbsent := by
  intro law
  have same : ConfigEquivalent halted halted := ⟨rfl, Complexity.Tape.Equivalent.refl _⟩
  obtain ⟨d, impossible, _⟩ := law (n := 0) (a := halted) (b := halted) (c := halted) same rfl
  change (none : Option Configuration) = some d at impossible
  cases impossible

def family : Registration arena (type_of% @afterMoves_equivalent) where
  actual := moveActual
  bridge := Iff.rfl
  variation := ⟨@afterMoves_equivalent, moveAbsent, replacement_fails⟩
  sensitivity := sensitivity arena.Law moveActual moveAbsent replacement_fails
  dependence := moveDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@afterMoves_equivalent) (Realization moveSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.afterMoves_equivalent.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.AfterMovesEquivalent.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize moveSignature
    (fun _ c fuel => afterMoves fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhasePrimitives
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AfterMovesEquivalent

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
