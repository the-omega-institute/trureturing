/- GID: D5/S0/Rewriting/TypedSKProofAcceptance
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKProofAcceptance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Replay two physical observations on one annotated SK input and verify its declared type. -/

import D5.S0.Computability.WordNetwork.Simulation
import D5.S0.Computability.BinaryMachine.StackEncoding
import D5.S0.Rewriting.TypedSKCodec
import D5.S0.Rewriting.TypedSKNormalization

/-! The verifier executes the supplied finite programs from one exact input.
The link to declarative typing takes explicit soundness and completeness
contracts for those programs. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKProofAcceptance

open TypedSK TypedSKCodec
open TypedSK.Normalization (advance step? step_preserves terminates)
open D5.S0.Computability

/-- A verifier receives immutable program and input-format data. Both
formats use the same canonical bits, with fixed physical framing. -/
inductive InputFormat where
  | bits
  | registers (additionalRegisters : Nat)

structure Target (states : Nat) where
  program : WordNetwork.Program states
  format : InputFormat

def Target.initial {states : Nat} (target : Target states) (input : Bits) : WordNetwork.Config :=
  match target.format with
  | .bits => WordNetwork.initial target.program input
  | .registers n =>
    let slots : Complexity.StackMachine.Registers n := fun r => if r = 0 then input else []
    ⟨Fin.castLE target.program.fits target.program.start,
      WordNetwork.encodeTape (Complexity.StackEncoding.homeTape slots)⟩

inductive ReadError where
  | fuel
  | fault (reason : WordNetwork.Fault)
  | unreadableTape

private def readOutcome : Option (WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape)) →
    Except ReadError (Bool × Bits)
  | none => .error .fuel
  | some (.inl fault) => .error (.fault fault)
  | some (.inr (accepted, tape)) =>
    match WordNetwork.decodeTape tape with
    | none => .error .unreadableTape
    | some tape => .ok (accepted, tape.output)

/-- Read an actual complete target halt using the specified bit-prefix
convention. Any invalid physical tape is returned separately. -/
def readRun {states : Nat} (target : Target states)
    (fuel : Nat) (input : Bits) : Except ReadError (Bool × Bits) :=
  readOutcome (WordNetwork.run target.program fuel (target.initial input))

structure Evidence where
  checkingFuel : Nat
  evaluationFuel : Nat
  normal : Term

inductive Failure where
  | checkRun (reason : ReadError)
  | checkRejected
  | typeResultMismatch
  | evaluationRun (reason : ReadError)
  | evaluationRejected
  | normalFormMismatch

/-- Replay both word programs on the same encoded context and term. The
purported normal form is checked against the complete output frame, which
also carries the original context. -/
def accept {k l : Nat} (checker : Target k) (evaluator : Target l)
    (Γ : List Ty) (t : Term) (a : Ty) (proof : Evidence) : Except Failure Unit :=
  let input := encodeInput Γ t
  match readRun checker proof.checkingFuel input with
  | .error why => .error (.checkRun why)
  | .ok (false, _) => .error .checkRejected
  | .ok (true, bits) =>
    if bits = encodeResult (.accepted a) then
      match readRun evaluator proof.evaluationFuel input with
      | .error why => .error (.evaluationRun why)
      | .ok (false, _) => .error .evaluationRejected
      | .ok (true, bits) =>
        if bits = encodeInput Γ proof.normal then .ok () else .error .normalFormMismatch
    else .error .typeResultMismatch

private theorem replay_iff {k l : Nat} (checker : Target k)
    (evaluator : Target l) (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence) :
    accept checker evaluator Γ t a e = .ok () ↔
      readRun checker e.checkingFuel (encodeInput Γ t) =
        .ok (true, encodeResult (.accepted a)) ∧
      readRun evaluator e.evaluationFuel (encodeInput Γ t) =
        .ok (true, encodeInput Γ e.normal) := by
  unfold accept
  cases checkedEq : readRun checker e.checkingFuel (encodeInput Γ t) with
  | error why => simp [checkedEq]
  | ok checked =>
    obtain ⟨decision, bits⟩ := checked
    cases decision with
    | false => simp [checkedEq]
    | true =>
      by_cases sameType : bits = encodeResult (.accepted a)
      · cases evaluatedEq : readRun evaluator e.evaluationFuel (encodeInput Γ t) with
        | error why => simp [checkedEq, sameType, evaluatedEq]
        | ok result =>
          obtain ⟨decision, bits⟩ := result
          cases decision <;> simp [checkedEq, sameType, evaluatedEq]
      · simp [checkedEq, sameType]

/-- For the same replay budgets, changing the asserted type or normal form
cannot turn one accepted certificate into another accepted certificate.
Both comparisons use complete canonical frames. -/
private theorem replay_claim_unique {k l : Nat} (checker : Target k)
    (evaluator : Target l) (Γ : List Ty) (t : Term) (a a' : Ty)
    (checkFuel evalFuel : Nat) (u u' : Term)
    (first : accept checker evaluator Γ t a ⟨checkFuel, evalFuel, u⟩ = .ok ())
    (second : accept checker evaluator Γ t a' ⟨checkFuel, evalFuel, u'⟩ = .ok ()) :
    a = a' ∧ u = u' := by
  obtain ⟨checked, evaluated⟩ :=
    (replay_iff checker evaluator Γ t a ⟨checkFuel, evalFuel, u⟩).mp first
  obtain ⟨checked', evaluated'⟩ :=
    (replay_iff checker evaluator Γ t a' ⟨checkFuel, evalFuel, u'⟩).mp second
  have types : encodeResult (.accepted a) = encodeResult (.accepted a') := by
    exact congrArg Prod.snd (Except.ok.inj (checked.symm.trans checked'))
  have terms : encodeInput Γ u = encodeInput Γ u' := by
    exact congrArg Prod.snd (Except.ok.inj (evaluated.symm.trans evaluated'))
  have typeRead := congrArg decodeResult types
  rw [decodeResult_encodeResult, decodeResult_encodeResult] at typeRead
  have termRead := congrArg decodeInput terms
  rw [decodeInput_encodeInput, decodeInput_encodeInput] at termRead
  exact ⟨Result.accepted.inj (Option.some.inj typeRead), congrArg Prod.snd (Option.some.inj termRead)⟩

private theorem run_retains_result {states : Nat} (p : WordNetwork.Program states)
    (fuel extra : Nat) (c : WordNetwork.Config)
    (out : WordNetwork.Fault ⊕ (Bool × WordNetwork.Tape))
    (reached : WordNetwork.run p fuel c = some out) :
    WordNetwork.run p (fuel + extra) c = some out := by
  induction fuel generalizing c with
  | zero => simp [WordNetwork.run] at reached
  | succ fuel ih =>
    rw [show fuel.succ + extra = (fuel + extra).succ from Nat.succ_add _ _]
    rw [WordNetwork.run] at reached ⊢
    cases hTick : WordNetwork.tick p c with
    | next next => exact ih next (by simpa only [hTick] using reached)
    | halt decision tape => simpa only [hTick] using reached
    | invalid fault => simpa only [hTick] using reached

private theorem successful_observation_stable {states : Nat} (p : Target states)
    (input : Bits) (fuel extra : Nat) (bits : Bits)
    (observed : readRun p fuel input = .ok (true, bits)) :
    readRun p (fuel + extra) input = .ok (true, bits) := by
  let initial := p.initial input
  change readOutcome (WordNetwork.run p.program fuel initial) = .ok (true, bits) at observed
  change readOutcome (WordNetwork.run p.program (fuel + extra) initial) = .ok (true, bits)
  cases h : WordNetwork.run p.program fuel initial with
  | none => simp [readOutcome, h] at observed
  | some outcome =>
    have preserved : WordNetwork.run p.program (fuel + extra) initial = some outcome :=
      run_retains_result p.program fuel extra initial outcome h
    rw [preserved]
    simpa only [h] using observed

/-- The accepted type and normal form are unique even if the submitter
changes either budget. Adding fuel preserves each successful observation. -/
theorem replay_conclusions_unique {k l : Nat} (checker : Target k)
    (evaluator : Target l) (Γ : List Ty) (t : Term) (a a' : Ty) (e e' : Evidence)
    (first : accept checker evaluator Γ t a e = .ok ())
    (second : accept checker evaluator Γ t a' e' = .ok ()) :
    a = a' ∧ e.normal = e'.normal := by
  obtain ⟨checked, evaluated⟩ := (replay_iff checker evaluator Γ t a e).mp first
  obtain ⟨checked', evaluated'⟩ := (replay_iff checker evaluator Γ t a' e').mp second
  let checkFuel := e.checkingFuel + e'.checkingFuel
  let evalFuel := e.evaluationFuel + e'.evaluationFuel
  have replay : accept checker evaluator Γ t a ⟨checkFuel, evalFuel, e.normal⟩ = .ok () :=
    (replay_iff checker evaluator Γ t a _).mpr
      ⟨successful_observation_stable checker _ _ e'.checkingFuel _ checked,
        successful_observation_stable evaluator _ _ e'.evaluationFuel _ evaluated⟩
  have replay' : accept checker evaluator Γ t a' ⟨checkFuel, evalFuel, e'.normal⟩ = .ok () := by
    apply (replay_iff checker evaluator Γ t a' _).mpr
    exact ⟨by simpa only [checkFuel, Nat.add_comm] using
        successful_observation_stable checker _ _ e.checkingFuel _ checked',
      by simpa only [evalFuel, Nat.add_comm] using
        successful_observation_stable evaluator _ _ e.evaluationFuel _ evaluated'⟩
  exact replay_claim_unique checker evaluator Γ t a a' checkFuel evalFuel e.normal e'.normal
    replay replay'

/-- The premises describe the actual executable programs below, including
all finite fuel values on acceptance. They refer to the same canonical
bits and to the selected source strategy. -/
structure ExecutionContract {k l : Nat} (checker : Target k) (evaluator : Target l) : Prop where
  checkSound : ∀ Γ t a fuel,
    readRun checker fuel (encodeInput Γ t) = .ok (true, encodeResult (.accepted a)) →
      HasType Γ t a
  checkComplete : ∀ Γ t a, HasType Γ t a → ∃ fuel,
    readRun checker fuel (encodeInput Γ t) = .ok (true, encodeResult (.accepted a))
  evalSound : ∀ Γ t a u fuel, HasType Γ t a →
    readRun evaluator fuel (encodeInput Γ t) = .ok (true, encodeInput Γ u) →
    ∃ steps, advance steps t = some u ∧ step? u = none
  evalComplete : ∀ Γ t a u steps, HasType Γ t a →
    advance steps t = some u → step? u = none → ∃ fuel,
    readRun evaluator fuel (encodeInput Γ t) = .ok (true, encodeInput Γ u)

private theorem advance_preserves (Γ : List Ty) (a : Ty) (n : Nat) (t u : Term)
    (typed : HasType Γ t a) (ran : advance n t = some u) : HasType Γ u a := by
  induction n generalizing t with
  | zero =>
    have eq : t = u := Option.some.inj ran
    subst u
    exact typed
  | succ n ih =>
    cases step : step? t with
    | none => simp [advance, step] at ran
    | some v =>
      exact ih v (step_preserves Γ t v a step typed) (by simpa [advance, step] using ran)

/-- Acceptance forces typing of the fixed input and the selected normal
form. The proof uses the execution results of both word programs. -/
theorem accept_sound {k l : Nat} {checker : Target k}
    {evaluator : Target l} (valid : ExecutionContract checker evaluator)
    (Γ : List Ty) (t : Term) (a : Ty) (e : Evidence)
    (approved : accept checker evaluator Γ t a e = .ok ()) :
    HasType Γ t a ∧ HasType Γ e.normal a ∧ step? e.normal = none := by
  obtain ⟨checked, evaluated⟩ := (replay_iff checker evaluator Γ t a e).mp approved
  have typed := valid.checkSound Γ t a e.checkingFuel checked
  obtain ⟨steps, path, normal⟩ := valid.evalSound Γ t a e.normal e.evaluationFuel typed evaluated
  exact ⟨typed, advance_preserves Γ a steps t e.normal typed path, normal⟩

/-- The verifier is complete for a fixed annotated term when both
executable programs satisfy their actual execution contracts. -/
theorem accepted_iff_type {k l : Nat} {checker : Target k}
    {evaluator : Target l} (valid : ExecutionContract checker evaluator)
    (Γ : List Ty) (t : Term) (a : Ty) :
    (∃ e, accept checker evaluator Γ t a e = .ok ()) ↔ HasType Γ t a := by
  constructor
  · rintro ⟨e, yes⟩
    exact (accept_sound valid Γ t a e yes).1
  · intro typed
    obtain ⟨checkFuel, checked⟩ := valid.checkComplete Γ t a typed
    obtain ⟨steps, u, path, normal, _⟩ := terminates Γ t a typed
    obtain ⟨evalFuel, evaluated⟩ := valid.evalComplete Γ t a u steps typed path normal
    exact ⟨⟨checkFuel, evalFuel, u⟩, (replay_iff checker evaluator Γ t a _).mpr
      ⟨checked, evaluated⟩⟩

/-- Existentially quantifying the input yields the Hilbert derivability
statement. The function above only verifies given input and evidence. -/
theorem derives_iff_acceptance {k l : Nat} {checker : Target k}
    {evaluator : Target l} (valid : ExecutionContract checker evaluator)
    (Γ : List Ty) (a : Ty) :
    Derives Γ a ↔ ∃ t e, accept checker evaluator Γ t a e = .ok () := by
  rw [derives_iff]
  constructor
  · rintro ⟨t, check⟩
    obtain ⟨e, yes⟩ := (accepted_iff_type valid Γ t a).mpr ((infer_iff Γ t a).mp check)
    exact ⟨t, e, yes⟩
  · rintro ⟨t, e, yes⟩
    exact ⟨t, (infer_iff Γ t a).mpr ((accepted_iff_type valid Γ t a).mp ⟨e, yes⟩)⟩

private def immediateHalt (decision : Bool) : Target 1 :=
  ⟨⟨by decide, 0, Vector.ofFn fun _ => Vector.ofFn fun _ => .halt decision⟩, .bits⟩

-- Exercise replay with literal physical transitions before using a typing contract.
example : accept (immediateHalt true) (immediateHalt true) [] (.var 0) (.atom 0)
    ⟨0, 1, .var 0⟩ = .error (.checkRun .fuel) := rfl

example : accept (immediateHalt false) (immediateHalt true) [] (.var 0) (.atom 0)
    ⟨1, 1, .var 0⟩ = .error .checkRejected := rfl

example : accept (immediateHalt true) (immediateHalt true) [] (.var 0) (.atom 0)
    ⟨1, 1, .var 0⟩ = .error .typeResultMismatch := rfl

-- The registered-controller entry adds boundaries around the exact raw bits.
example : ({ program := (immediateHalt true).program, format := .registers 4 } : Target 1).initial
      [true, false] = ⟨0, ⟨[0], [3, 2, 1, 3, 3, 3, 3, 3]⟩⟩ := rfl

end D5.S0.Rewriting.TypedSKProofAcceptance
