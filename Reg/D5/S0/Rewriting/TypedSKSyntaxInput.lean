import D5.S0.Rewriting.TypedSKSyntaxInput
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKSyntaxInput

open _root_.D5.S0.Rewriting.TypedSK (Ty Term)
open _root_.D5.S0.Rewriting.TypedSKCodec (Bits encodeInput decodeInput decodeInput_encodeInput Token putToken)
open _root_.D5.S0.Rewriting.TypedSKStackCompile (syntaxFrameMachine)
open _root_.D5.S0.Rewriting.TypedSKSyntaxInput
open _root_.D5.S0.Computability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev frameSignature : Signature :=
  signature Bits (fun _ => Nat) (fun _ => Option (Bool × Complexity.StackMachine.Registers 1))

private def frameActual : Realization frameSignature :=
  realize frameSignature (fun _ input fuel => Complexity.StackMachine.runInput syntaxFrameMachine fuel input)
    (fun e => nomatch e)

private def frameExhausted : Realization frameSignature :=
  realize frameSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem frameDepends : ObservationalDependence frameSignature frameActual := by
  intro role
  cases role
  obtain ⟨out, done⟩ := framing_rejects_malformed [] rfl
  change Complexity.StackMachine.runInput syntaxFrameMachine 8 [] = some (false, out) at done
  refine ⟨[], 0, 8, ?_⟩
  intro same
  change none = Complexity.StackMachine.runInput syntaxFrameMachine 8 [] at same
  rw [done] at same
  cases same

namespace FramingEncoding

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Ty, Term) (fun _ => Nat) (fun _ => Option (Bool × Complexity.StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => Complexity.StackMachine.runInput syntaxFrameMachine fuel (encodeInput p.1 p.2))
    (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term),
    ∃ fuel, O.readout () ⟨Γ, t⟩ fuel = some (true, frameSlots [] [])

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, h⟩ := law [] (.var 0)
  cases h

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨fuel, done⟩ := framing_accepts_encoding [] (.var 0)
  refine ⟨⟨[], .var 0⟩, 0, fuel, ?_⟩
  intro same
  change none = Complexity.StackMachine.runInput syntaxFrameMachine fuel (encodeInput [] (.var 0)) at same
  rw [done] at same
  cases same


def family : Registration arena (type_of% @framing_accepts_encoding) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@framing_accepts_encoding, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@framing_accepts_encoding) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSyntaxInput.framing_accepts_encoding.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSyntaxInput.FramingEncoding.family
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
    (fun _ p fuel => Complexity.StackMachine.runInput syntaxFrameMachine fuel (encodeInput p.1 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSyntaxInput
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FramingEncoding

namespace UnaryHeader

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Bool, Σ _ : Bits, Bits) (fun _ => Nat) (fun _ => Option Bool)

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ p fuel => (fromFrameState fuel 0 (false :: p.1 :: false :: p.2.1) p.2.2).map Prod.fst)
    (fun e => nomatch e)

private def forged : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => some true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (variableName : Bool) (fuel : Nat) (payload frames : Bits)
    (accepts : O.readout () ⟨variableName, payload, frames⟩ fuel = some true),
    ∃ name rest remaining, payload = List.replicate name true ++ false :: rest ∧
      remaining + (name + 6) = fuel ∧
      (fromFrameState remaining 0 rest (unarySlot variableName frames)).map Prod.fst = some true

private theorem replacement_fails : ¬ arena.Law forged := by
  intro law
  obtain ⟨name, rest, remaining, _, spent, _⟩ := law false 0 [] [] rfl
  omega

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨true, [false], [true]⟩, 0, 30, ?_⟩
  change (fromFrameState 0 0 [false, true, false, false] [true]).map Prod.fst ≠
    (fromFrameState 30 0 [false, true, false, false] [true]).map Prod.fst
  decide +kernel

def family : Registration arena (type_of% @framing_accepts_unary_header) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@framing_accepts_unary_header, forged, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual forged replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@framing_accepts_unary_header) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSyntaxInput.framing_accepts_unary_header.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSyntaxInput.UnaryHeader.family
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
    (fun _ p fuel => (fromFrameState fuel 0 (false :: p.1 :: false :: p.2.1) p.2.2).map Prod.fst) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSyntaxInput
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnaryHeader

namespace Packet

-- The source predicate is precisely a finite Option Bool equality.
local instance acceptedDecidable (fuel : Nat) (input frames : Bits) :
    Decidable (accepted fuel input frames) :=
  inferInstanceAs (Decidable ((fromFrameState fuel 0 input frames).map Prod.fst = some true))

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Bits, Bits) (fun _ => Nat) (fun _ => Bool)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => decide (accepted fuel p.1 p.2)) (fun e => nomatch e)

private def forged : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (fuel : Nat) (bits frames : Bits) (accept : O.readout () ⟨bits, frames⟩ fuel = true),
    bits = [] ∨ ∃ token rest, bits = putToken token rest

private theorem replacement_fails : ¬ arena.Law forged := by
  intro law
  rcases law 0 [false] [] rfl with empty | ⟨token, rest, packet⟩
  · cases empty
  · have length := congrArg List.length packet
    cases token <;> simp only [putToken, List.length_cons, List.length_nil] at length <;> omega

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let input := encodeInput [] (.var 0)
  obtain ⟨fuel, done⟩ := framing_accepts_encoding [] (.var 0)
  refine ⟨⟨input, []⟩, 0, fuel, ?_⟩
  have positive : accepted fuel input [] := by
    unfold accepted
    change (Complexity.StackMachine.runInput syntaxFrameMachine fuel input).map Prod.fst = some true
    rw [done] <;> rfl
  have zero : ¬ accepted 0 input [] := by
    intro impossible
    change (none : Option Bool) = some true at impossible
    cases impossible
  change decide (accepted 0 input []) ≠ decide (accepted fuel input [])
  simp [zero, positive]

def family : Registration arena (type_of% @framing_accepts_packet) where
  actual := actual
  bridge := by simp [arena, actual, realize]
  variation := ⟨by simpa [arena, actual, realize] using @framing_accepts_packet,
    forged, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual forged replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@framing_accepts_packet) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSyntaxInput.framing_accepts_packet.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSyntaxInput.Packet.family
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
    (fun _ p fuel => decide (accepted fuel p.1 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSyntaxInput
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Packet

namespace FramingExact

private abbrev arena : Arena where
  signature := frameSignature
  Law O := ∀ input : Bits,
    (∃ fuel out, O.readout () input fuel = some (true, out)) ↔
      ∃ Γ t, decodeInput input = some (Γ, t)

private theorem replacement_fails : ¬ arena.Law frameExhausted := by
  intro law
  obtain ⟨_, _, h⟩ := (law (encodeInput [] (.var 0))).mpr
    ⟨[], .var 0, decodeInput_encodeInput [] (.var 0)⟩
  cases h

def family : Registration arena (type_of% @framing_accepts_iff_decode) where
  actual := frameActual
  bridge := Iff.rfl
  variation := ⟨@framing_accepts_iff_decode, frameExhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law frameActual frameExhausted replacement_fails
  dependence := frameDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@framing_accepts_iff_decode) (Realization frameSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSyntaxInput.framing_accepts_iff_decode.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSyntaxInput.FramingExact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frameSignature
    (fun _ input fuel => Complexity.StackMachine.runInput syntaxFrameMachine fuel input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSyntaxInput
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FramingExact

namespace FramingMalformed

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Bits) (fun _ => Option (Bool × Complexity.StackMachine.Registers 1))

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ _ input => Complexity.StackMachine.runInput syntaxFrameMachine (16 * input.length + 8) input)
    (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (input : Bits) (invalid : decodeInput input = none),
    ∃ out, O.readout () () input = some (false, out)

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, h⟩ := law [] rfl
  cases h

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let input := encodeInput [] (.var 0)
  obtain ⟨badOut, bad⟩ := framing_rejects_malformed [] rfl
  obtain ⟨fuel, good⟩ := framing_accepts_encoding [] (.var 0)
  refine ⟨(), [], input, ?_⟩
  intro same
  change Complexity.StackMachine.runInput syntaxFrameMachine (16 * ([] : Bits).length + 8) [] =
    Complexity.StackMachine.runInput syntaxFrameMachine (16 * input.length + 8) input at same
  have rejected : Complexity.StackMachine.runInput syntaxFrameMachine (16 * input.length + 8) input =
      some (false, badOut) := same.symm.trans bad
  have impossible := Complexity.StackMachine.run_deterministic syntaxFrameMachine
    (Complexity.StackMachine.initial syntaxFrameMachine input) rejected good
  have decisions := congrArg Prod.fst impossible
  cases decisions

def family : Registration arena (type_of% @framing_rejects_malformed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@framing_rejects_malformed, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@framing_rejects_malformed) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSyntaxInput.framing_rejects_malformed.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSyntaxInput.FramingMalformed.family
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
    (fun _ _ input => Complexity.StackMachine.runInput syntaxFrameMachine (16 * input.length + 8) input)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSyntaxInput
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FramingMalformed

private abbrev preflightSignature : Signature :=
  signature Bits (fun _ => Nat) (fun _ => Option (Bool × Complexity.StackMachine.Registers 2))

private def preflightActual : Realization preflightSignature :=
  realize preflightSignature (fun _ input fuel => Complexity.StackMachine.runInput preflight fuel input)
    (fun e => nomatch e)

private def preflightExhausted : Realization preflightSignature :=
  realize preflightSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem preflightDepends : ObservationalDependence preflightSignature preflightActual := by
  intro role
  cases role
  obtain ⟨fuel, decision, out, _, done, _, _⟩ := preflight_run []
  refine ⟨[], 0, fuel, ?_⟩
  intro same
  change none = Complexity.StackMachine.runInput preflight fuel [] at same
  rw [done] at same
  cases same

namespace PreflightRun

private abbrev arena : Arena where
  signature := preflightSignature
  Law O := ∀ input : Bits,
    ∃ steps decision out, steps ≤ 21 * input.length + 14 ∧
      O.readout () input steps = some (decision, out) ∧
      out 0 = input ∧ (decision = true ↔ ∃ Γ t, decodeInput input = some (Γ, t))

private theorem replacement_fails : ¬ arena.Law preflightExhausted := by
  intro law
  obtain ⟨_, _, _, _, h, _, _⟩ := law []
  cases h

def family : Registration arena (type_of% @preflight_run) where
  actual := preflightActual
  bridge := Iff.rfl
  variation := ⟨@preflight_run, preflightExhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law preflightActual preflightExhausted replacement_fails
  dependence := preflightDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@preflight_run) (Realization preflightSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSyntaxInput.preflight_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSyntaxInput.PreflightRun.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize preflightSignature
    (fun _ input fuel => Complexity.StackMachine.runInput preflight fuel input) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSyntaxInput
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PreflightRun

namespace PreflightClears

private abbrev readoutSignature : Signature :=
  signature (Σ _ : List Ty, Term) (fun _ => Nat) (fun _ => Option (Bool × Complexity.StackMachine.Registers 2))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p fuel => Complexity.StackMachine.runInput preflight fuel (encodeInput p.1 p.2))
    (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term),
    ∃ steps, steps ≤ 21 * (encodeInput Γ t).length + 14 ∧
      O.readout () ⟨Γ, t⟩ steps = some (true, preflightSlots (encodeInput Γ t) [] [])

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, h⟩ := law [] (.var 0)
  cases h

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨fuel, _, done⟩ := preflight_accepts_and_clears [] (.var 0)
  refine ⟨⟨[], .var 0⟩, 0, fuel, ?_⟩
  intro same
  change none = Complexity.StackMachine.runInput preflight fuel (encodeInput [] (.var 0)) at same
  rw [done] at same
  cases same

def family : Registration arena (type_of% @preflight_accepts_and_clears) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@preflight_accepts_and_clears, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@preflight_accepts_and_clears) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSyntaxInput.preflight_accepts_and_clears.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSyntaxInput.PreflightClears.family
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
    (fun _ p fuel => Complexity.StackMachine.runInput preflight fuel (encodeInput p.1 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSyntaxInput
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PreflightClears

namespace WordHalt

private abbrev readoutSignature : Signature :=
  signature Bits (fun _ => Nat) (fun _ => Option (WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape)))

private theorem fits : (Complexity.StackCompile.compile preflight).states + 1 ≤ 4096 := by
  have count := (preflight_word_halt []).1
  rw [count] <;> decide

private def actual : Realization readoutSignature :=
  realize readoutSignature
    (fun _ input fuel => WordNetwork.run (WordNetwork.compile (Complexity.StackCompile.compile preflight) fits)
      fuel (WordNetwork.initial (WordNetwork.compile (Complexity.StackCompile.compile preflight) fits) input))
    (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ input : Bits,
    let _fits : (Complexity.StackCompile.compile preflight).states + 1 ≤ 4096 := fits
    (Complexity.StackCompile.compile preflight).states + 1 = 2171 ∧
      ∃ steps tape decision, steps ≤ Complexity.StackCompile.budget preflight input.length (21 * input.length + 14) ∧
        O.readout () input steps = some (.inr (decision, WordNetwork.encodeTape tape)) ∧
        tape.output = input ∧ (WordNetwork.encodeTape tape).size ≤ input.length + 2 * steps ∧
        (decision = true ↔ ∃ Γ t, decodeInput input = some (Γ, t))

private theorem replacement_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, _, _, _, h, _, _, _⟩ := law []
  cases h

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨_, fuel, tape, decision, _, done, _, _, _⟩ := preflight_word_halt []
  refine ⟨[], 0, fuel, ?_⟩
  intro same
  change none = WordNetwork.run (WordNetwork.compile (Complexity.StackCompile.compile preflight) fits)
    fuel (WordNetwork.initial (WordNetwork.compile (Complexity.StackCompile.compile preflight) fits) []) at same
  rw [done] at same
  cases same

def family : Registration arena (type_of% @preflight_word_halt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@preflight_word_halt, exhausted, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@preflight_word_halt) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSyntaxInput.preflight_word_halt.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSyntaxInput.WordHalt.family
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
    (fun _ input fuel => WordNetwork.run (WordNetwork.compile (Complexity.StackCompile.compile preflight) fits)
      fuel (WordNetwork.initial (WordNetwork.compile (Complexity.StackCompile.compile preflight) fits) input)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSyntaxInput
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordHalt

end
end Reg.D5.S0.Rewriting.TypedSKSyntaxInput
