import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S0.Computability.WordNetwork.Simulation

namespace Reg.D5.S0.Computability.WordNetwork.Simulation

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature where
  Params := Unit
  State := fun _ => Complexity.Tape
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Option Complexity.Tape
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ t => decodeTape (encodeTape t)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ t, r.readout () () t = some t

abbrev sourceScope := type_of% (@decode_encode_tape)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : (none : Option Complexity.Tape) = some ⟨[], []⟩ := h ⟨[], []⟩
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨decode_encode_tape, rejected, rejected_fails⟩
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
    refine ⟨(), ⟨[], []⟩, ⟨[], [.blank]⟩, ?_⟩
    change decodeTape (encodeTape ⟨[], []⟩) ≠ decodeTape (encodeTape ⟨[], [.blank]⟩)
    rw [decode_encode_tape, decode_encode_tape]
    intro impossible
    cases impossible

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@decode_encode_tape) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.decode_encode_tape.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Simulation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ t => decodeTape (encodeTape t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Simulation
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


namespace BitLoader

abbrev Parameters := Σ _ : Complexity.Machine, List Bool

abbrev signature : Signature where
  Params := Parameters
  State := fun p => Program (p.1.states + 1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Config
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p program => initial program p.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⟨1, ⟨[], []⟩⟩) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096) (input : List Bool),
    r.readout () ⟨m, input⟩ (compile m fits) = encodeConfig m fits (Complexity.initial m input)

abbrev sourceScope := type_of% (@initial_encode)

private def haltMachine : Complexity.Machine := ⟨1, 0, fun _ _ => .halt true⟩

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : (1 : Nat) = 0 :=
    congrArg (fun c : Config => c.state.val) (h haltMachine (by decide) [])
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨by
    intro m fits input
    simpa only [arena, actual, realize] using initial_encode m fits input,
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
    let p := compile haltMachine (by decide)
    refine ⟨⟨haltMachine, []⟩, p, { p with start := 1 }, ?_⟩
    intro same
    have impossible : (0 : Nat) = 1 := congrArg (fun c : Config => c.state.val) same
    cases impossible

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@initial_encode) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.initial_encode.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Simulation.BitLoader.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p program => initial program p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Simulation
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BitLoader


private def sampleMachine : Complexity.Machine :=
  ⟨1, 0, fun q _ => .halt (q == 0)⟩

namespace ConfigEncoding

abbrev signature : Signature where
  Params := Unit
  State := fun _ => Complexity.Machine
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ m => m.states + 1) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096) (c : Complexity.Config m),
    (encodeConfig m fits c).Valid (r.readout () () m)

abbrev sourceScope := type_of% (@encode_config_valid)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have invalid := h sampleMachine (by decide) (Complexity.initial sampleMachine [])
  exact Nat.not_lt_zero _ invalid.1

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@encode_config_valid, rejected, rejected_fails⟩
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
    cases i
    refine ⟨(), sampleMachine, ⟨0, 0, fun _ _ => .halt true⟩, ?_⟩
    change (2 : Nat) ≠ 1
    decide

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@encode_config_valid) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.encode_config_valid.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Simulation.ConfigEncoding.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => m.states + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Simulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ConfigEncoding

namespace OneTick

abbrev signature : Signature where
  Params := Complexity.Machine
  State := Complexity.Config
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ m => (Bool × Complexity.Tape) ⊕ Complexity.Config m
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ m c => Complexity.step m c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => .inl (false, ⟨[], []⟩)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096) (c : Complexity.Config m),
    tick (compile m fits) (encodeConfig m fits c) =
      Sum.elim (fun (b, t) => Outcome.halt b (encodeTape t))
        (fun next => Outcome.next (encodeConfig m fits next)) (r.readout () m c)

abbrev sourceScope := type_of% (@tick_encode)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : Outcome.halt true ⟨[], []⟩ = Outcome.halt false ⟨[], []⟩ :=
    h sampleMachine (by decide) (Complexity.initial sampleMachine [])
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨tick_encode, rejected, rejected_fails⟩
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
    refine ⟨sampleMachine, ⟨0, ⟨[], []⟩⟩, ⟨1, ⟨[], []⟩⟩, ?_⟩
    change Sum.inl (α := Bool × Complexity.Tape) (β := Complexity.Config sampleMachine)
      (true, ⟨[], []⟩) ≠ .inl (false, ⟨[], []⟩)
    intro impossible
    cases impossible

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@tick_encode) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.tick_encode.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Simulation.OneTick.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m c => Complexity.step m c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Simulation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OneTick

namespace Fuel

abbrev Parameters := Σ _ : Complexity.Machine, Nat

abbrev signature : Signature where
  Params := Parameters
  State := fun p => Complexity.Config p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Option (Bool × Complexity.Tape)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p c => Complexity.run p.1 p.2 c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ (m : Complexity.Machine) (fits : m.states + 1 ≤ 4096)
      (fuel : Nat) (c : Complexity.Config m),
    run (compile m fits) fuel (encodeConfig m fits c) =
      (r.readout () ⟨m, fuel⟩ c).map (fun (b, t) => Sum.inr (b, encodeTape t))

abbrev sourceScope := type_of% (@run_encode)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : (some (.inr (true, ⟨[], []⟩)) : Option (Fault ⊕ (Bool × Tape))) = none :=
    h sampleMachine (by decide) 1 (Complexity.initial sampleMachine [])
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨run_encode, rejected, rejected_fails⟩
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
    refine ⟨⟨sampleMachine, 1⟩, ⟨0, ⟨[], []⟩⟩, ⟨1, ⟨[], []⟩⟩, ?_⟩
    change (some (true, ⟨[], []⟩) : Option (Bool × Complexity.Tape)) ≠ some (false, ⟨[], []⟩)
    intro impossible
    cases impossible

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@run_encode) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.run_encode.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Simulation.Fuel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c => Complexity.run p.1 p.2 c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Simulation
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fuel


namespace HaltReadout

abbrev signature : Signature where
  Params := Unit
  State := fun _ => Complexity.Tape
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => List Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ t => t.output) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => [true]) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ (fuel : Nat) (c : Complexity.Config biTagReference)
      (b : Bool) (t : Complexity.Tape),
    Complexity.run biTagReference fuel c = some (b, t) →
    b = true ∧ t.read = .blank ∧ r.readout () () t = []

abbrev sourceScope := type_of% (@bi_tag_empty_output_at_halt)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : [true] = ([] : List Bool) :=
    (h 1 ⟨5, ⟨[], []⟩⟩ true ⟨[], []⟩ rfl).2.2
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨bi_tag_empty_output_at_halt, rejected, rejected_fails⟩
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
    refine ⟨(), ⟨[], []⟩, ⟨[], [.bit true]⟩, ?_⟩
    change ([] : List Bool) ≠ [true]
    decide

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@bi_tag_empty_output_at_halt) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.bi_tag_empty_output_at_halt.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Simulation.HaltReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t.output) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Simulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HaltReadout


namespace BiTagLoader

abbrev signature : Signature where
  Params := Unit
  State := fun _ => Complexity.Tape
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Complexity.Symbol
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ tape => tape.read) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => .blank) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {q h : Nat} (input : BiTagInput.Input q h),
    r.readout () () (BiTagInput.load input).tape = .bit false

abbrev sourceScope := type_of% (@BiTagInput.load_scans_data)

private def singletonInput : BiTagInput.Input 1 1 where
  productions := fun e _ => e.elim0
  beforeTag := [0]
  tag := 0
  afterTag := []
  hasLetter := Or.inl (by decide)
  spacerBlocks := 0

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : Complexity.Symbol.blank = .bit false := h singletonInput
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨by
    intro q h input
    exact BiTagInput.load_scans_data input,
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
    refine ⟨(), ⟨[], []⟩, ⟨[], [.bit true]⟩, ?_⟩
    change Complexity.Symbol.blank ≠ .bit true
    intro impossible
    cases impossible

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@BiTagInput.load_scans_data) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagInput.load_scans_data.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.Simulation.BiTagLoader.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ tape => tape.read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.Simulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BiTagLoader

end Reg.D5.S0.Computability.WordNetwork.Simulation
