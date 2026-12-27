/- GID: D5/S0/Rewriting/TypedSKExecutableAcceptance
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKExecutableAcceptance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fixed word-network checker and normalizer verify the same annotated SK proof. -/

import D5.S0.Rewriting.TypedSKCheckNetwork
import D5.S0.Rewriting.TypedSKNormalizerReplay

/-! Verify annotated SK proofs by decoding both word networks’ terminal tapes. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKExecutableAcceptance

open D5.S0.Computability
open TypedSK (Ty Term HasType Derives infer)
open TypedSKCodec (Bits encodeInput encodeResult)
open TypedSKProofAcceptance (Target Failure Evidence readRun ExecutionContract)
open TypedSK.Normalization (advance step?)

/-- The compact checker consumes exactly the bit loader of the verifier. -/
def checkingTarget : Target 4008 := ⟨TypedSKCheckNetwork.network, .bits⟩

/-- This is the actual bounded verifier on one canonical input to both
machines. The supplied fuel cannot change an observation already reached. -/
def accept (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence) : Except Failure Unit :=
  TypedSKProofAcceptance.accept checkingTarget TypedSKNormalizerReplay.target Γ t a e

private theorem checker_initial (input : Bits) :
    checkingTarget.initial input = WordNetwork.initial TypedSKCheckNetwork.network input := rfl

private theorem read_checker_halt (input : Bits) (fuel : Nat) (decision : Bool)
    (tape : Complexity.Tape)
    (h : WordNetwork.run TypedSKCheckNetwork.network fuel
      (WordNetwork.initial TypedSKCheckNetwork.network input) =
        some (.inr (decision, WordNetwork.encodeTape tape))) :
    readRun checkingTarget fuel input = .ok (decision, tape.output) := by
  unfold readRun
  rw [checker_initial, show checkingTarget.program = TypedSKCheckNetwork.network from rfl, h]
  change ((match WordNetwork.decodeTape (WordNetwork.encodeTape tape) with
    | none => Except.error TypedSKProofAcceptance.ReadError.unreadableTape
    | some t => Except.ok (decision, t.output)) :
      Except TypedSKProofAcceptance.ReadError (Bool × Bits)) = Except.ok (decision, tape.output)
  rw [WordNetwork.decode_encode_tape]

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
    have read := read_checker_halt input fuel decision tape halted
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
    have answer : TypedSKCodec.checkInput (encodeInput Γ t) = .accepted a := by
      rw [TypedSKCodec.checkInput_encodeInput, (TypedSK.infer_iff Γ t a).mpr typed]
    obtain ⟨_, fuel, tape, _, _, _, run, code, _⟩ :=
      TypedSKCheckNetwork.checker_network_total (encodeInput Γ t)
    rw [answer] at run code
    exact ⟨fuel, (read_checker_halt (encodeInput Γ t) fuel true tape run).trans
      (congrArg (fun bits =>
        (.ok (true, bits) : Except TypedSKProofAcceptance.ReadError (Bool × Bits))) code)⟩

private theorem normal_exact {Γ : List Ty} {u v : Term} (h : encodeInput Γ u = encodeInput Γ v) :
    u = v := by
  have decoded := congrArg TypedSKCodec.decodeInput h
  simp only [TypedSKCodec.decodeInput_encodeInput, Option.some.injEq, Prod.mk.injEq,
    true_and] at decoded
  exact decoded

/-- Both verifier consumers satisfy the execution contract on their
actual word tables and their original loader formats. -/
private theorem executable_contract :
    ExecutionContract checkingTarget TypedSKNormalizerReplay.target := by
  constructor
  · intro Γ t a fuel h
    exact (checker_replay Γ t a).mp ⟨fuel, h⟩
  · intro Γ t a h
    exact (checker_replay Γ t a).mpr h
  · intro Γ t a claimed fuel typed accepted
    obtain ⟨steps, normal, time, ran, irreducible, _, _, _, replay⟩ :=
      TypedSKNormalizerReplay.complete_replay Γ t a typed
    have observed := replay fuel
    change readRun TypedSKNormalizerReplay.target fuel (encodeInput Γ t) = _ at observed
    by_cases fits : time ≤ fuel
    · rw [ite_eq_left fits, accepted] at observed
      have code := congrArg Prod.snd (Except.ok.inj observed)
      have same := normal_exact code
      subst claimed
      exact ⟨steps, ran, irreducible⟩
    · rw [ite_eq_right fits, accepted] at observed
      cases observed
  · intro Γ t a claimed steps typed path normal
    obtain ⟨_, _, time, _, _, _, unique, _, replay⟩ :=
      TypedSKNormalizerReplay.complete_replay Γ t a typed
    have observed := replay time
    rw [ite_eq_left (Nat.le_refl _), ← unique steps claimed path normal] at observed
    exact ⟨time, observed⟩

/-- An accepted evidence submission preserves typing through reduction
and gives an irreducible output. -/
theorem accept_sound (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence)
    (ok : accept Γ t a e = .ok ()) :
    HasType Γ t a ∧ HasType Γ e.normal a ∧ step? e.normal = none :=
  TypedSKProofAcceptance.accept_sound executable_contract Γ t a e ok

/-- For a fixed annotated term, some replay evidence is accepted exactly
when the declared type has a derivation for that term. -/
theorem accepted_iff_type (Γ : List Ty) (t : Term) (a : Ty) :
    (∃ e, accept Γ t a e = .ok ()) ↔ HasType Γ t a := by
  constructor
  · rintro ⟨e, approved⟩
    exact (accept_sound Γ t a e approved).1
  · exact (TypedSKProofAcceptance.accepted_iff_type executable_contract Γ t a).mpr

/-- A derivable type admits an input and accepted evidence. This
quantification is separate from the executable verifier. -/
theorem derives_iff_acceptance (Γ : List Ty) (a : Ty) :
    Derives Γ a ↔ ∃ t e, accept Γ t a e = .ok () :=
  TypedSKProofAcceptance.derives_iff_acceptance executable_contract Γ a

end D5.S0.Rewriting.TypedSKExecutableAcceptance
