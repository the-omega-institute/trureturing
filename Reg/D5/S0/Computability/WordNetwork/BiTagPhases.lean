import D5.S0.Computability.WordNetwork.BiTagPhases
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

private def inputAtTag (tag : Fin 2) : Input 1 2 :=
  ⟨fun _ _ => .one 0 1, [], tag, [0], Or.inr (by simp), 0⟩

private def workingInput : Input 1 2 := inputAtTag 0

private def terminalInput : Input 1 2 := inputAtTag 1

private def rotatingInput : Input 1 2 :=
  { workingInput with
    beforeTag := [0]
    afterTag := []
    hasLetter := Or.inl (by simp) }

private abbrev runSignature : Signature :=
  signature Configuration (fun _ => Nat) (fun _ => Option (Bool × Complexity.Tape))

private def runActual : Realization runSignature :=
  realize runSignature (fun _ c fuel => Complexity.run biTagReference fuel c) (fun e => nomatch e)

private def runAbsent : Realization runSignature :=
  realize runSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem runDepends : ObservationalDependence runSignature runActual := by
  intro role
  cases role
  refine ⟨halted, 0, 1, ?_⟩
  intro same
  change (none : Option (Bool × Complexity.Tape)) = some (true, ⟨[], []⟩) at same
  cases same

private abbrev moveSignature : Signature :=
  signature Configuration (fun _ => Nat) (fun _ => Option Configuration)

private def moveActual : Realization moveSignature :=
  realize moveSignature (fun _ c fuel => afterMoves fuel c) (fun e => nomatch e)

private def moveAbsent : Realization moveSignature :=
  realize moveSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem moveDepends : ObservationalDependence moveSignature moveActual := by
  intro role
  cases role
  refine ⟨halted, 0, 1, ?_⟩
  intro same
  change (some halted : Option Configuration) = none at same
  cases same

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
    owner := `D5.S0.Computability.WordNetwork.BiTagPhases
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
    owner := `D5.S0.Computability.WordNetwork.BiTagPhases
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

namespace NonterminalTagStep

private abbrev arena : Arena where
  signature := moveSignature
  Law R := ∀ {q h : Nat} (p : Input q h) (c : Configuration)
    (e : Fin (h - 1)) (a : Fin q) (tail : List (Fin q))
    (atHead : p.beforeTag = []) (tagIndex : p.tag.val = e.val) (letters : p.afterTag = a :: tail)
    (sync : Synchronized p c),
    let next := match p.productions e a with
      | .one first tag =>
        { p with
          beforeTag := tail ++ [first]
          tag := tag
          afterTag := []
          hasLetter := Or.inl (by simp) }
      | .two first second tag =>
        { p with
          beforeTag := tail ++ [first, second]
          tag := tag
          afterTag := []
          hasLetter := Or.inl (by simp) }
    ∃ fuel after, 0 < fuel ∧ R.readout () c fuel = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none

private theorem absent_fails : ¬ arena.Law moveAbsent := by
  intro law
  obtain ⟨_, after, _, impossible, _, _⟩ :=
    law workingInput (load workingInput) 0 0 [] rfl rfl rfl (load_synchronized workingInput)
  change (none : Option Configuration) = some after at impossible
  cases impossible

def family : Registration arena (type_of% @nonterminal_tag_step) where
  actual := moveActual
  bridge := Iff.rfl
  variation := ⟨@nonterminal_tag_step, moveAbsent, absent_fails⟩
  sensitivity := sensitivity arena.Law moveActual moveAbsent absent_fails
  dependence := moveDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nonterminal_tag_step) (Realization moveSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.nonterminal_tag_step.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.NonterminalTagStep.family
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
    owner := `D5.S0.Computability.WordNetwork.BiTagPhases
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "body", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NonterminalTagStep

namespace SynchronizedRotation

private abbrev arena : Arena where
  signature := moveSignature
  Law R := ∀ {q h : Nat} (p : Input q h) (c : Configuration)
    (a : Fin q) (tail : List (Fin q)) (tags : 2 ≤ h) (before : p.beforeTag = a :: tail)
    (sync : Synchronized p c),
    let next := { p with
      beforeTag := tail
      afterTag := p.afterTag ++ [a]
      hasLetter := Or.inr (by simp) }
    ∃ fuel after, 0 < fuel ∧ R.readout () c fuel = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none

private theorem absent_fails : ¬ arena.Law moveAbsent := by
  intro law
  obtain ⟨_, after, _, impossible, _, _⟩ := law rotatingInput (load rotatingInput)
    0 [] (by decide) rfl (load_synchronized rotatingInput)
  change (none : Option Configuration) = some after at impossible
  cases impossible

def family : Registration arena (type_of% @synchronized_rotation) where
  actual := moveActual
  bridge := Iff.rfl
  variation := ⟨@synchronized_rotation, moveAbsent, absent_fails⟩
  sensitivity := sensitivity arena.Law moveActual moveAbsent absent_fails
  dependence := moveDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@synchronized_rotation) (Realization moveSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.synchronized_rotation.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.SynchronizedRotation.family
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
    owner := `D5.S0.Computability.WordNetwork.BiTagPhases
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SynchronizedRotation

namespace SynchronizedTerminalHalts

private abbrev arena : Arena where
  signature := runSignature
  Law R := ∀ {q h : Nat} (p : Input q h) (c : Configuration)
    (letters : 0 < q) (tags : 2 ≤ h) (atHead : p.beforeTag = [])
    (terminal : p.tag.val + 1 = h) (sync : Synchronized p c),
    ∃ fuel tape earlier spacers padding, R.readout () c fuel = some (true, tape) ∧
      tape.right = (.blank :: b :: b :: (earlier ++ [sep, sep] ++
        List.replicate (8 * q * (h + 1) + 5 + 2 * spacers) b ++ [sep] ++
        p.afterTag.flatMap aData ++ [b, b, b])) ++ List.replicate padding .blank

private theorem absent_fails : ¬ arena.Law runAbsent := by
  intro law
  obtain ⟨_, tape, _, _, _, impossible, _⟩ := law terminalInput (load terminalInput)
    (by decide) (by decide) rfl rfl (load_synchronized terminalInput)
  change (none : Option (Bool × Complexity.Tape)) = some (true, tape) at impossible
  cases impossible

def family : Registration arena (type_of% @synchronized_terminal_halts) where
  actual := runActual
  bridge := Iff.rfl
  variation := ⟨@synchronized_terminal_halts, runAbsent, absent_fails⟩
  sensitivity := sensitivity arena.Law runActual runAbsent absent_fails
  dependence := runDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@synchronized_terminal_halts) (Realization runSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.synchronized_terminal_halts.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.SynchronizedTerminalHalts.family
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
    owner := `D5.S0.Computability.WordNetwork.BiTagPhases
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SynchronizedTerminalHalts

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
