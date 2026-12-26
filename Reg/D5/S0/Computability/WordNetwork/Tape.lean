import Lean.Elab.Tactic.Omega
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S0.Computability.WordNetwork.Tape

namespace Reg.D5.S0.Computability.WordNetwork.Tape

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev TickParameters := Σ states : Nat, Program states

abbrev signature : Signature where
  Params := TickParameters
  State := fun _ => Config
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Outcome
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p c => tick p.2 c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => .invalid .state) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {states : Nat} (p : Program states) (c : Config)
      (_ : c.Valid states),
    match r.readout () ⟨states, p⟩ c with
    | .next next =>
      next.Valid states ∧ c.tape.size ≤ next.tape.size ∧
        next.tape.size ≤ c.tape.size + (if c.tape.size = 0 then 2 else 1)
    | .halt _ tape => tape = c.tape
    | .invalid _ => False

abbrev sourceScope := type_of% (@tick_valid)

private def haltProgram : Program 1 :=
  ⟨by decide, 0, Vector.replicate 1 (Vector.replicate 4 (.halt true))⟩

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  exact h haltProgram (initial haltProgram []) (initial_valid haltProgram []).1

def family : Registration arena sourceScope where
  actual := actual
  bridge := by
    constructor
    · intro h states p c hc
      have step := @h states p c hc
      cases ht : tick p c <;> (simp [actual, realize, ht] at step ⊢; try exact step)
    · intro h states p c hc
      have step := @h states p c hc
      cases ht : tick p c <;> (simp [actual, realize, ht] at step ⊢; try exact step)
  variation := ⟨by
    intro states p c hc
    cases ht : tick p c <;> simpa [actual, realize, ht] using tick_valid p c hc,
    rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨1, haltProgram⟩, initial haltProgram [], ⟨1, ⟨[], []⟩⟩, ?_⟩
    change Outcome.halt true ⟨[], []⟩ ≠ Outcome.invalid .state
    intro impossible
    cases impossible

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@tick_valid) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.tick_valid.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Tape.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c => tick p.2 c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Tape
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace Loader

abbrev signature : Signature where
  Params := TickParameters
  State := fun _ => List Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Config
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p input => initial p.2 input) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⟨0, ⟨[], []⟩⟩) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {states : Nat} (p : Program states) (input : List Bool),
    (initial p input).Valid states ∧ (r.readout () ⟨states, p⟩ input).tape.size = input.length

abbrev sourceScope := type_of% (@initial_valid)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : (0 : Nat) = 1 := (h haltProgram [true]).2
  omega

def family : Registration arena sourceScope where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨by
    intro states p input
    simpa only [arena, actual, realize] using initial_valid p input,
    rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨1, haltProgram⟩, [], [true], ?_⟩
    intro heq
    have impossible : (0 : Nat) = 1 := congrArg (fun c : Config => c.tape.size) heq
    omega

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@initial_valid) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.initial_valid.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Tape.Loader.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p input => initial p.2 input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Tape
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Loader


namespace Growth

abbrev signature : Signature where
  Params := Unit
  State := fun _ => _root_.D5.S0.Computability.WordNetwork.Tape
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ t => t.size) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {states : Nat} {p : Program states} {n : Nat} {c last : Config}
      (_ : Advances p n c last) (_ : c.Valid states),
    last.Valid states ∧ r.readout () () last.tape ≤
      c.tape.size + n + (if c.tape.size = 0 ∧ n ≠ 0 then 1 else 0)

abbrev sourceScope := type_of% (@advances_valid)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let c := initial haltProgram []
  have impossible : (1 : Nat) ≤ 0 :=
    (@h 1 haltProgram 0 c c (.zero c) (initial_valid haltProgram []).1).2
  omega

def family : Registration arena sourceScope where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨by
    intro states p n c last hr hc
    simpa only [arena, actual, realize] using advances_valid hr hc,
    rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), ⟨[], []⟩, ⟨[0], []⟩, ?_⟩
    change (0 : Nat) ≠ 1
    decide

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@advances_valid) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.advances_valid.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Tape.Growth.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t.size) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Tape
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Growth


namespace InstructionWords

abbrev signature : Signature where
  Params := Nat
  State := fun _ => Word × Word
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ states => Option (Instruction states)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ words => Instruction.ofWords words) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, (0, 12), (0, 13), ?_⟩
  change (some (.halt false) : Option (Instruction 0)) ≠ some (.halt true)
  intro impossible
  cases impossible

namespace Single

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {states : Nat} (fits : states ≤ 4096) (i : Instruction states),
    r.readout () states (i.toWords fits) = some i

abbrev sourceScope := type_of% (@Instruction.ofWords_toWords)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : (none : Option (Instruction 0)) = some (.halt false) :=
    h (by decide) (.halt false : Instruction 0)
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨by
    intro states fits i
    exact Instruction.ofWords_toWords fits i,
    rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@Instruction.ofWords_toWords) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.Instruction.ofWords_toWords.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Tape.InstructionWords.Single.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ words => Instruction.ofWords words) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Tape
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Single

namespace Table

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {states : Nat} (p : Program states) (q : Fin states) (s : Fin 4),
    r.readout () states (p.wordTable.get q |>.get s) = some (p.rom.get q |>.get s)

abbrev sourceScope := type_of% (@Program.wordTable_read)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : (none : Option (Instruction 1)) = some (.halt true) := h haltProgram 0 0
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨by
    intro states p q s
    exact Program.wordTable_read p q s,
    rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@Program.wordTable_read) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.Program.wordTable_read.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Tape.InstructionWords.Table.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ words => Instruction.ofWords words) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Tape
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Table

end InstructionWords

end Reg.D5.S0.Computability.WordNetwork.Tape
