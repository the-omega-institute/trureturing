/- GID: D5/S0/Rewriting/TypedSKExecutableAcceptance
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKExecutableAcceptance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/Rewriting/TypedSKExecutableAcceptance.accept_sound; instance=D5/S0/Rewriting/TypedSKExecutableAcceptance.accept
   digest: The fixed word-network checker and normalizer verify the same annotated SK proof. -/

import D5.S0.Rewriting.TypedSKCheckNetwork
import D5.S0.Rewriting.TypedSKProofAcceptance
import D5.S0.Rewriting.TypedSKTerminal

/-! Verify annotated SK proofs by decoding both word networks’ terminal tapes. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKExecutableAcceptance

open D5.S0.Computability
open TypedSK (Ty Term HasType Derives infer)
open TypedSKCodec (Bits encodeInput encodeResult)
open TypedSKProofAcceptance (Target Failure Evidence readRun replay_iff)
open TypedSK.Normalization (advance step?)

/-- The compact checker consumes exactly the bit loader of the verifier. -/
def checkingTarget : Target 4008 := ⟨TypedSKCheckNetwork.network, .bits⟩

/-- The normalizer starts on the home tape of its five registers. -/
def normalizingTarget : Target 3596 := ⟨TypedSKSharedLoop.network, .registers 4⟩

/-- This is the actual bounded verifier on one canonical input to both
machines. The supplied fuel cannot change an observation already reached. -/
def accept (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence) : Except Failure Unit :=
  TypedSKProofAcceptance.accept checkingTarget normalizingTarget Γ t a e

private theorem checker_initial (input : Bits) :
    checkingTarget.initial input = WordNetwork.initial TypedSKCheckNetwork.network input := rfl

private theorem read_halt {states : Nat} (machine : Target states)
    (input : Bits) (fuel : Nat) (decision : Bool) (tape : Complexity.Tape)
    (h : WordNetwork.run machine.program fuel (machine.initial input) =
        some (.inr (decision, WordNetwork.encodeTape tape))) :
    readRun machine fuel input = .ok (decision, tape.output) := by
  unfold readRun
  rw [h]
  change ((match WordNetwork.decodeTape (WordNetwork.encodeTape tape) with
    | none => Except.error TypedSKProofAcceptance.ReadError.unreadableTape
    | some t => Except.ok (decision, t.output)) :
      Except TypedSKProofAcceptance.ReadError (Bool × Bits)) = Except.ok (decision, tape.output)
  rw [WordNetwork.decode_encode_tape]

private theorem normalizer_initial (Γ : List Ty) (t : Term) :
    normalizingTarget.initial (encodeInput Γ t) = TypedSKSharedLoop.load (encodeInput Γ t) :=
  (TypedSKTerminal.terminal_run Γ t).1.symm

private theorem read_checker_exact {input : Bits} {fuel : Nat} {b : Bool} {output : Bits}
    (h : readRun checkingTarget fuel input = .ok (b, output)) :
    ∃ t : Complexity.Tape,
      WordNetwork.run TypedSKCheckNetwork.network fuel
        (WordNetwork.initial TypedSKCheckNetwork.network input) =
          some (.inr (b, WordNetwork.encodeTape t)) ∧ t.output = output := by
  have transfer := TypedSKCheckNetwork.network_run fuel input
  cases source : Complexity.runInput
      (Complexity.StackCompile.compile TypedSKCheckMachine.checker) fuel input with
  | none =>
    have empty : WordNetwork.run TypedSKCheckNetwork.network fuel
        (WordNetwork.initial TypedSKCheckNetwork.network input) = none := by
      rw [transfer, source] <;> rfl
    unfold readRun at h
    rw [checker_initial, show checkingTarget.program = TypedSKCheckNetwork.network from rfl,
      empty] at h
    cases h
  | some result =>
    obtain ⟨decision, tape⟩ := result
    have halted : WordNetwork.run TypedSKCheckNetwork.network fuel
        (WordNetwork.initial TypedSKCheckNetwork.network input) =
          some (.inr (decision, WordNetwork.encodeTape tape)) := by
      rw [transfer, source] <;> rfl
    have read := read_halt checkingTarget input fuel decision tape halted
    have same : (decision, tape.output) = (b, output) := Except.ok.inj (read.symm.trans h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨tape, halted, rfl⟩

private theorem exact_accepted_code {Γ : List Ty} {t : Term} {a : Ty}
    (h : encodeResult (TypedSKCodec.checkInput (encodeInput Γ t)) = encodeResult (.accepted a)) :
    HasType Γ t a := by
  have same := congrArg TypedSKCodec.decodeResult h
  simp only [TypedSKCodec.decodeResult_encodeResult, Option.some.injEq] at same
  rw [TypedSKCodec.checkInput_encodeInput] at same
  cases inferred : infer Γ t with
  | none => simp only [inferred, reduceCtorEq] at same
  | some actual =>
    have aEq : actual = a := by simpa only [inferred, TypedSKCodec.Result.accepted.injEq] using same
    exact (TypedSK.infer_iff Γ t a).mp (by simpa only [aEq] using inferred)

private theorem checker_halt {Γ : List Ty} {t : Term} {a : Ty} (typed : HasType Γ t a) :
    ∃ fuel tape, WordNetwork.run TypedSKCheckNetwork.network fuel
      (WordNetwork.initial TypedSKCheckNetwork.network (encodeInput Γ t)) =
        some (.inr (true, WordNetwork.encodeTape tape)) ∧
      tape.output = encodeResult (.accepted a) := by
  have answer : TypedSKCodec.checkInput (encodeInput Γ t) = .accepted a := by
    rw [TypedSKCodec.checkInput_encodeInput, (TypedSK.infer_iff Γ t a).mpr typed]
  obtain ⟨_, fuel, tape, _, _, _, run, code, _⟩ :=
    TypedSKCheckNetwork.checker_network_total (encodeInput Γ t)
  rw [answer] at run code
  exact ⟨fuel, tape, run, code⟩

/-- A successful checker replay yields precisely the annotated type of the
input. Every typable input has a successful replay. -/
theorem checker_replay (Γ : List Ty) (t : Term) (a : Ty) :
    (∃ fuel, readRun checkingTarget fuel (encodeInput Γ t) =
      .ok (true, encodeResult (.accepted a))) ↔
      HasType Γ t a := by
  constructor
  · rintro ⟨fuel, h⟩
    obtain ⟨tape, run, output⟩ := read_checker_exact h
    have correct :=
      TypedSKCheckNetwork.checker_network_observation (encodeInput Γ t) fuel true tape run
    exact exact_accepted_code (correct.2.symm.trans output)
  · intro typed
    obtain ⟨fuel, tape, run, code⟩ := checker_halt typed
    exact ⟨fuel, by rw [read_halt checkingTarget (encodeInput Γ t) fuel true tape run, code]⟩

/-- The submitted budgets reach both physical halts on the original bits.
The decoded output retains the context and records exactly the term
reached by source reduction. -/
theorem accept_sound (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence)
    (ok : accept Γ t a e = .ok ()) :
    HasType Γ t a ∧ HasType Γ e.normal a ∧ step? e.normal = none ∧
    ∃ (steps : Nat) (checkerTape normalTape : Complexity.Tape),
      advance steps t = some e.normal ∧
      WordNetwork.run TypedSKCheckNetwork.network e.checkingFuel
        (WordNetwork.initial TypedSKCheckNetwork.network (encodeInput Γ t)) =
          some (.inr (true, WordNetwork.encodeTape checkerTape)) ∧
      checkerTape.output = encodeResult (.accepted a) ∧
      WordNetwork.run TypedSKSharedLoop.network e.evaluationFuel
        (TypedSKSharedLoop.load (encodeInput Γ t)) =
          some (.inr (true, WordNetwork.encodeTape normalTape)) ∧
      normalTape.output = encodeInput Γ e.normal ∧
      TypedSKCodec.decodeInput normalTape.output = some (Γ, e.normal) := by
  obtain ⟨checked, evaluated⟩ :=
    (replay_iff checkingTarget normalizingTarget Γ t a e).mp ok
  obtain ⟨checkerTape, halt, result⟩ := read_checker_exact checked
  have correct := TypedSKCheckNetwork.checker_network_observation
    (encodeInput Γ t) e.checkingFuel true checkerTape halt
  have typed := exact_accepted_code (correct.2.symm.trans result)
  obtain ⟨steps, u, _, time, tape, path, normal, ht, _, _, _, _, output, decoded, exactRun⟩ :=
    (TypedSKTerminal.terminal_run Γ t).2 a typed
  have observed := exactRun e.evaluationFuel
  unfold TypedSKTerminal.observe at observed
  by_cases fits : time ≤ e.evaluationFuel
  · rw [if_pos fits] at observed
    have read := read_halt normalizingTarget (encodeInput Γ t) e.evaluationFuel true tape
      (by rw [normalizer_initial]; exact observed)
    have code : tape.output = encodeInput Γ e.normal :=
      congrArg Prod.snd (Except.ok.inj (read.symm.trans evaluated))
    have same : u = e.normal := by
      rw [code, TypedSKCodec.decodeInput_encodeInput] at decoded
      exact congrArg Prod.snd (Option.some.inj decoded.symm)
    subst u
    exact ⟨typed, ht, normal, steps, checkerTape, tape, path, halt, result, observed,
      output, decoded⟩
  · rw [if_neg fits] at observed
    unfold readRun at evaluated
    rw [normalizer_initial, show normalizingTarget.program = TypedSKSharedLoop.network from rfl,
      observed] at evaluated
    cases evaluated

/-- For a fixed annotated term, use the actual checker halt and the
normalizer's positive threshold as the two budgets of a submission. -/
theorem accepted_iff_type (Γ : List Ty) (t : Term) (a : Ty) :
    (∃ e, accept Γ t a e = .ok ()) ↔ HasType Γ t a := by
  constructor
  · rintro ⟨e, approved⟩
    exact (accept_sound Γ t a e approved).1
  · intro typed
    obtain ⟨fuel, checkerTape, checked, code⟩ := checker_halt typed
    obtain ⟨_, u, _, time, normalTape, _, _, _, _, _, _, _, output, _, exactRun⟩ :=
      (TypedSKTerminal.terminal_run Γ t).2 a typed
    have evaluated := exactRun time
    rw [if_pos (Nat.le_refl _)] at evaluated
    have read := read_halt normalizingTarget (encodeInput Γ t) time true normalTape
      (by rw [normalizer_initial]; exact evaluated)
    rw [output] at read
    refine ⟨⟨fuel, time, u⟩, (replay_iff checkingTarget normalizingTarget Γ t a _).mpr
      ⟨?_, read⟩⟩
    have check := read_halt checkingTarget (encodeInput Γ t) fuel true checkerTape checked
    rw [code] at check
    exact check

/-- Quantifying the submitted term in the fixed-input equivalence yields
Hilbert derivability. The verifier requires both the term and its evidence. -/
theorem derives_iff_acceptance (Γ : List Ty) (a : Ty) :
    Derives Γ a ↔ ∃ t e, accept Γ t a e = .ok () := by
  rw [TypedSK.derives_iff]
  constructor
  · rintro ⟨t, check⟩
    exact ⟨t, (accepted_iff_type Γ t a).mpr ((TypedSK.infer_iff Γ t a).mp check)⟩
  · rintro ⟨t, e, yes⟩
    exact ⟨t, (TypedSK.infer_iff Γ t a).mpr ((accepted_iff_type Γ t a).mp ⟨e, yes⟩)⟩

end D5.S0.Rewriting.TypedSKExecutableAcceptance
