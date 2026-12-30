import D5.S0.Computability.WordNetwork.BiTagSegment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagSegment

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagSegment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Parameters := Σ _ : List Row, List Row

private abbrev readoutSignature : Signature :=
  signature Parameters (fun _ => Config) (fun _ => Option End)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p c => replay c (p.1 ++ p.2)) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (c : Config) (rows suffix : List Row),
    O.readout () ⟨rows, suffix⟩ c =
      match replay c rows with
      | some (.inl last) => replay last suffix
      | some (.inr terminal) => if suffix.isEmpty then some (.inr terminal) else none
      | none => none

private def first : Config := ⟨0, ⟨[], []⟩⟩
private def second : Config := ⟨1, ⟨[], []⟩⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have eq := law first [] []
  change none = some (Sum.inl first : End) at eq
  cases eq

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨[], []⟩, first, second, ?_⟩
  intro same
  change some (Sum.inl first : End) = some (.inl second) at same
  have h : first = second := Sum.inl.inj (Option.some.inj same)
  exact (by decide : (0 : Word) ≠ 1) (congrArg Config.state h)

def family : Registration arena (type_of% @replay_append) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@replay_append, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replay_append) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSegment.replay_append.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSegment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p c => replay c (p.1 ++ p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSegment
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end


namespace RowCheck

private abbrev rowSignature := signature Row (fun _ => Config) (fun _ => Option Outcome)

private def actual : Realization rowSignature :=
  realize rowSignature (fun _ r c => rowTick c r) (fun e => nomatch e)

private def erased : Realization rowSignature :=
  realize rowSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := rowSignature
  Law O := ∀ (c : Config) (r : Row) (outcome : Outcome),
    O.readout () r c = some outcome ↔ readRow c = some r ∧ tick program c = outcome

private def start : Config := ⟨5, ⟨[], []⟩⟩
private def unreachable : Config := ⟨6, ⟨[], []⟩⟩
private def stop : Row := ⟨5, 0, 0, 13⟩

private theorem accepted :
    readRow start = some stop ∧ tick program start = .halt true start.tape :=
  ⟨by decide +kernel, rfl⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have eq := (law start stop (.halt true start.tape)).mpr accepted
  change none = some (Outcome.halt true start.tape) at eq
  cases eq

private theorem actual_depends : ObservationalDependence rowSignature actual := by
  intro role
  cases role
  refine ⟨stop, start, unreachable, ?_⟩
  intro same
  have halt := (rowTick_iff _ _ _).mpr accepted
  change rowTick start stop = rowTick unreachable stop at same
  rw [halt] at same
  change some (Outcome.halt true start.tape) = none at same
  cases same

def family : Registration arena (type_of% @rowTick_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rowTick_iff, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rowTick_iff) (Realization rowSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSegment.rowTick_iff.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSegment.RowCheck.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ r c => rowTick c r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSegment
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RowCheck


private abbrev ReplaySignature := signature (List Row) (fun _ => Config) (fun _ => Option End)

private def replayActual : Realization ReplaySignature :=
  realize ReplaySignature (fun _ rows c => replay c rows) (fun e => nomatch e)

private def replayEmpty : Realization ReplaySignature :=
  realize ReplaySignature (fun _ _ _ => none) (fun e => nomatch e)

private def haltConfig : Config := ⟨5, ⟨[], []⟩⟩
private def stopRow : Row := ⟨5, 0, 0, 13⟩

private theorem halt_replay : replay haltConfig [stopRow] = some (.inr (true, haltConfig.tape)) := by
  have one : rowTick haltConfig stopRow = some (.halt true haltConfig.tape) :=
    (rowTick_iff _ _ _).mpr ⟨by decide +kernel, rfl⟩
  simp [replay, one]

private theorem replay_depends : ObservationalDependence ReplaySignature replayActual := by
  intro role
  cases role
  refine ⟨[], first, second, ?_⟩
  intro same
  change some (Sum.inl first : End) = some (.inl second) at same
  exact (by decide : (0 : Word) ≠ 1)
    (congrArg Config.state (Sum.inl.inj (Option.some.inj same)))

namespace TerminalSound

private def wrong : Realization ReplaySignature :=
  realize ReplaySignature (fun _ _ c => some (.inr (true, c.tape))) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := ReplaySignature
  Law O := ∀ (c : Config) (rows : List Row) (b : Bool) (t : Tape),
    O.readout () rows c = some (.inr (b, t)) →
    run program rows.length c = some (.inr (b, t)) ∧
      run program (rows.length - 1) c = none

private theorem rejected : ¬ arena.Law wrong := by
  intro h
  have impossible := (h haltConfig [] true haltConfig.tape rfl).1
  change none = some (Sum.inr (true, haltConfig.tape) : Fault ⊕ (Bool × Tape)) at impossible
  cases impossible

def family : Registration arena (type_of% @replay_first_halt) where
  actual := replayActual
  bridge := Iff.rfl
  variation := ⟨@replay_first_halt, wrong, rejected⟩
  sensitivity := sensitivity arena.Law replayActual wrong rejected
  dependence := replay_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replay_first_halt) (Realization ReplaySignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSegment.replay_first_halt.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSegment.TerminalSound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ReplaySignature (fun _ rows c => replay c rows) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSegment
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TerminalSound

namespace PrefixSound

private def wrong : Realization ReplaySignature :=
  realize ReplaySignature (fun _ _ _ => some (.inl second)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := ReplaySignature
  Law O := ∀ (c last : Config) (rows : List Row),
    O.readout () rows c = some (.inl last) → Advances program rows.length c last

private theorem rejected : ¬ arena.Law wrong := by
  intro h
  have impossible := h first second [] rfl
  cases impossible

def family : Registration arena (type_of% @replay_prefix) where
  actual := replayActual
  bridge := Iff.rfl
  variation := ⟨@replay_prefix, wrong, rejected⟩
  sensitivity := sensitivity arena.Law replayActual wrong rejected
  dependence := replay_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replay_prefix) (Realization ReplaySignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSegment.replay_prefix.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSegment.PrefixSound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ReplaySignature (fun _ rows c => replay c rows) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSegment
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrefixSound


namespace TerminalComplete

private abbrev runSignature :=
  signature Nat (fun _ => Config) (fun _ => Option (Fault ⊕ (Bool × Tape)))

private def actual : Realization runSignature :=
  realize runSignature (fun _ fuel c => run program fuel c) (fun e => nomatch e)

private def wrong : Realization runSignature :=
  realize runSignature (fun _ _ c => some (.inr (true, c.tape))) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := runSignature
  Law O := ∀ (fuel : Nat) (c : Config) (b : Bool) (t : Tape),
    O.readout () fuel c = some (.inr (b, t)) →
    run program (fuel - 1) c = none →
    ∃ rows, rows.length = fuel ∧ replay c rows = some (.inr (b, t))

private theorem rejected : ¬ arena.Law wrong := by
  intro h
  obtain ⟨rows, size, accepted⟩ := h 0 haltConfig true haltConfig.tape rfl rfl
  cases rows with
  | nil => simp [replay] at accepted
  | cons row tail => simp at size

private theorem actual_depends : ObservationalDependence runSignature actual := by
  intro role
  cases role
  refine ⟨1, haltConfig, ⟨6, ⟨[], []⟩⟩, ?_⟩
  intro impossible
  change some (Sum.inr (true, haltConfig.tape) : Fault ⊕ (Bool × Tape)) =
    some (.inl .state) at impossible
  cases impossible

def family : Registration arena (type_of% @replay_of_first_halt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@replay_of_first_halt, wrong, rejected⟩
  sensitivity := sensitivity arena.Law actual wrong rejected
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replay_of_first_halt) (Realization runSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSegment.replay_of_first_halt.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSegment.TerminalComplete.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize runSignature (fun _ fuel c => run program fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSegment
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TerminalComplete


namespace PrefixComplete

private abbrev Parameters := Σ _ : Nat, Config

private abbrev prefixSignature := signature Parameters (fun _ => Config) (fun _ => Prop)

private def actual : Realization prefixSignature :=
  realize prefixSignature (fun _ p c => Advances program p.1 c p.2) (fun e => nomatch e)

private def wrong : Realization prefixSignature :=
  realize prefixSignature (fun _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := prefixSignature
  Law O := ∀ {n : Nat} {c last : Config},
    O.readout () ⟨n, last⟩ c →
      ∃ rows, rows.length = n ∧ replay c rows = some (.inl last)

private theorem rejected : ¬ arena.Law wrong := by
  intro h
  obtain ⟨rows, size, accepted⟩ := @h 0 first second trivial
  cases rows with
  | nil =>
      have impossible : first = second := by simpa [replay] using accepted
      exact (by decide : (0 : Word) ≠ 1) (congrArg Config.state impossible)
  | cons row tail => simp at size

private theorem actual_depends : ObservationalDependence prefixSignature actual := by
  intro role
  cases role
  refine ⟨⟨0, first⟩, first, second, ?_⟩
  intro equal
  change Advances program 0 first first = Advances program 0 second first at equal
  have impossible := equal.mp (Advances.zero first)
  cases impossible

def family : Registration arena (type_of% @replay_of_prefix) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@replay_of_prefix, wrong, rejected⟩
  sensitivity := sensitivity arena.Law actual wrong rejected
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replay_of_prefix) (Realization prefixSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagSegment.replay_of_prefix.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagSegment.PrefixComplete.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize prefixSignature (fun _ p c => Advances program p.1 c p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagSegment
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrefixComplete

end Reg.D5.S0.Computability.WordNetwork.BiTagSegment
