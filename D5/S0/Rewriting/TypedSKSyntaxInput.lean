/- GID: D5/S0/Rewriting/TypedSKSyntaxInput
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKSyntaxInput
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The literal framing machine accepts the unmodified encoding of annotated SK syntax. -/

import D5.S0.Rewriting.TypedSKCodec
import D5.S0.Rewriting.TypedSKStackCompile
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-! Bind the framing machine's whole-context input to the actual public
postfix codec. The proof treats types and annotations as syntax. -/

namespace D5.S0.Rewriting.TypedSKSyntaxInput

open TypedSK TypedSKCodec TypedSKStackCompile
open Complexity D5.S0.Computability

private def frameSlots (input frames : Bits) : StackMachine.Registers 1 :=
  fun r => if r = 0 then input else frames

private theorem readInput (input frames : Bits) : frameSlots input frames 0 = input := rfl
private theorem readFrames (input frames : Bits) : frameSlots input frames 1 = frames := rfl

private theorem setInput (input frames bits : Bits) :
    StackMachine.set (frameSlots input frames) 0 bits = frameSlots bits frames := by
  funext r
  fin_cases r <;> rfl

private theorem setFrames (input frames bits : Bits) :
    StackMachine.set (frameSlots input frames) 1 bits = frameSlots input bits := by
  funext r
  fin_cases r <;> rfl

attribute [local simp] readInput readFrames setInput setFrames

private def typeSlot (r : Bits) : Bits := false :: false :: r
private def termSlot (r : Bits) : Bits := false :: true :: r
private def contextSlot (r : Bits) : Bits := true :: r

private def fromFrameState (fuel : Nat) (state : Fin 37) (input frames : Bits) :
    Option (Bool × StackMachine.Registers 1) :=
  StackMachine.run syntaxFrameMachine fuel ⟨state, frameSlots input frames⟩

private theorem no_accept_at_zero (state : Fin 37) (input frames : Bits) :
    (fromFrameState 0 state input frames).map Prod.fst ≠ some true := by
  intro accepts
  change (none : Option Bool) = some true at accepts
  cases accepts

private theorem putTokens_eq_foldr (tokens : List Token) :
    putTokens tokens = tokens.foldr putToken [] := by
  induction tokens with
  | nil => rfl
  | cons token tokens ih => simp only [putTokens, List.foldr, ih]

private theorem foldTokens (ts us : List Token) (tail : Bits) :
    (ts ++ us).foldr putToken tail = ts.foldr putToken (us.foldr putToken tail) :=
  List.foldr_append

private theorem unaryAtom (n : Nat) (tail : Bits) :
    putToken (.atom n) tail = false :: false :: false :: (List.replicate n true ++ false :: tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := congrArg (fun w : Bits => w.drop 3) ih
    change (putToken (.atom n) tail).drop 3 = List.replicate n true ++ false :: tail at old
    have expand :
        putToken (.atom (n + 1)) tail = false :: false :: false :: true ::
          ((putToken (.atom n) tail).drop 3) := rfl
    rw [expand, old, List.replicate_succ, List.cons_append]

private theorem unaryVar (n : Nat) (tail : Bits) :
    putToken (.var n) tail = false :: true :: false :: (List.replicate n true ++ false :: tail) := by
  have payload := congrArg (fun w : Bits => w.drop 3) (unaryAtom n tail)
  change (putToken (.atom n) tail).drop 3 = List.replicate n true ++ false :: tail at payload
  have header : putToken (.var n) tail = false :: true :: false ::
      ((putToken (.atom n) tail).drop 3) := rfl
  rw [header, payload]

private theorem atomName (n fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + (n + 3)) 7 (List.replicate n true ++ false :: bits) frames =
      fromFrameState fuel 0 bits (typeSlot frames) := by
  induction n with
  | zero =>
    simp [fromFrameState, typeSlot, StackMachine.run, syntaxFrameMachine, StackMachine.branch]
  | succ n ih =>
    have ticks : fuel + (n + 1 + 3) = (fuel + (n + 3)) + 1 := by omega
    rw [ticks, List.replicate_succ, List.cons_append]
    simpa [fromFrameState, StackMachine.run, syntaxFrameMachine, StackMachine.branch] using ih

private theorem variableName (n fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + (n + 3)) 8 (List.replicate n true ++ false :: bits) frames =
      fromFrameState fuel 0 bits (termSlot frames) := by
  induction n with
  | zero =>
    simp [fromFrameState, termSlot, StackMachine.run, syntaxFrameMachine, StackMachine.branch]
  | succ n ih =>
    have ticks : fuel + (n + 1 + 3) = (fuel + (n + 3)) + 1 := by omega
    rw [ticks, List.replicate_succ, List.cons_append]
    simpa [fromFrameState, StackMachine.run, syntaxFrameMachine, StackMachine.branch] using ih

private theorem consumeAtom (n fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + (n + 6)) 0 (putToken (.atom n) bits) frames =
      fromFrameState fuel 0 bits (typeSlot frames) := by
  have ticks : fuel + (n + 6) = (fuel + (n + 3)) + 3 := by omega
  rw [ticks, unaryAtom]
  simpa [fromFrameState, StackMachine.run, syntaxFrameMachine, StackMachine.branch] using atomName n fuel bits frames

private theorem consumeVar (n fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + (n + 6)) 0 (putToken (.var n) bits) frames =
      fromFrameState fuel 0 bits (termSlot frames) := by
  have ticks : fuel + (n + 6) = (fuel + (n + 3)) + 3 := by omega
  rw [ticks, unaryVar]
  simpa [fromFrameState, StackMachine.run, syntaxFrameMachine, StackMachine.branch] using variableName n fuel bits frames

private theorem consumeArrow (fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + 9) 0 (putToken .arrow bits) (typeSlot (typeSlot frames)) =
      fromFrameState fuel 0 bits (typeSlot frames) := by
  simp [fromFrameState, putToken, typeSlot, StackMachine.run, syntaxFrameMachine, StackMachine.branch]

private theorem consumeK (fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + 9) 0 (putToken .k bits) (typeSlot (typeSlot frames)) =
      fromFrameState fuel 0 bits (termSlot frames) := by
  simp [fromFrameState, putToken, typeSlot, termSlot, StackMachine.run, syntaxFrameMachine, StackMachine.branch]

private theorem consumeS (fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + 11) 0 (putToken .s bits) (typeSlot (typeSlot (typeSlot frames))) =
      fromFrameState fuel 0 bits (termSlot frames) := by
  simp [fromFrameState, putToken, typeSlot, termSlot, StackMachine.run, syntaxFrameMachine, StackMachine.branch]

private theorem consumeApp (fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + 9) 0 (putToken .app bits) (termSlot (termSlot frames)) =
      fromFrameState fuel 0 bits (termSlot frames) := by
  simp [fromFrameState, putToken, termSlot, StackMachine.run, syntaxFrameMachine, StackMachine.branch]

private theorem consumeEmpty (fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + 4) 0 (putToken .emptyContext bits) frames =
      fromFrameState fuel 0 bits (contextSlot frames) := by
  simp [fromFrameState, putToken, contextSlot, StackMachine.run, syntaxFrameMachine, StackMachine.branch]

private theorem consumeAssumption (fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + 7) 0 (putToken .addAssumption bits) (typeSlot (contextSlot frames)) =
      fromFrameState fuel 0 bits (contextSlot frames) := by
  simp [fromFrameState, putToken, typeSlot, contextSlot, StackMachine.run, syntaxFrameMachine, StackMachine.branch]

private def typeFuel : Ty → Nat
  | .atom n => n + 6
  | .arr a b => 9 + typeFuel b + typeFuel a

private theorem consumeType (ty : Ty) (fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + typeFuel ty) 0 ((tyTokens ty).foldr putToken bits) frames =
      fromFrameState fuel 0 bits (typeSlot frames) := by
  induction ty generalizing fuel bits frames with
  | atom n => exact consumeAtom n fuel bits frames
  | arr a b ha hb =>
    simp only [typeFuel, tyTokens, foldTokens, List.foldr, ← Nat.add_assoc]
    rw [ha, hb]
    exact consumeArrow fuel bits frames

private def termFuel : Term → Nat
  | .var n => n + 6
  | .k a b => 9 + typeFuel b + typeFuel a
  | .s a b c => 11 + typeFuel c + typeFuel b + typeFuel a
  | .app f x => 9 + termFuel x + termFuel f

private theorem consumeTerm (term : Term) (fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + termFuel term) 0 ((termTokens term).foldr putToken bits) frames =
      fromFrameState fuel 0 bits (termSlot frames) := by
  induction term generalizing fuel bits frames with
  | var n => exact consumeVar n fuel bits frames
  | k a b =>
    simp only [termFuel, termTokens, foldTokens, List.foldr, ← Nat.add_assoc]
    rw [consumeType a, consumeType b]
    exact consumeK fuel bits frames
  | s a b c =>
    simp only [termFuel, termTokens, foldTokens, List.foldr, ← Nat.add_assoc]
    rw [consumeType a, consumeType b, consumeType c]
    exact consumeS fuel bits frames
  | app f x hf hx =>
    simp only [termFuel, termTokens, foldTokens, List.foldr, ← Nat.add_assoc]
    rw [hf, hx]
    exact consumeApp fuel bits frames

private def contextFuel : List Ty → Nat
  | [] => 4
  | a :: rest => 7 + typeFuel a + contextFuel rest

private theorem consumeContext (Γ : List Ty) (fuel : Nat) (bits frames : Bits) :
    fromFrameState (fuel + contextFuel Γ) 0 ((contextTokens Γ).foldr putToken bits) frames =
      fromFrameState fuel 0 bits (contextSlot frames) := by
  induction Γ generalizing fuel bits frames with
  | nil => exact consumeEmpty fuel bits frames
  | cons a rest ih =>
    simp only [contextFuel, contextTokens, foldTokens, List.foldr, ← Nat.add_assoc]
    rw [ih, consumeType a]
    exact consumeAssumption fuel bits frames

/-- The framing pass accepts every actual codec input, with a finite
budget determined by the complete annotations and variable indices. -/
theorem framing_accepts_encoding (Γ : List Ty) (t : Term) :
    ∃ fuel, StackMachine.runInput syntaxFrameMachine fuel (encodeInput Γ t) =
      some (true, frameSlots [] []) := by
  refine ⟨6 + termFuel t + contextFuel Γ, ?_⟩
  change fromFrameState (6 + termFuel t + contextFuel Γ) 0 (encodeInput Γ t) [] = _
  simp only [encodeInput, putTokens_eq_foldr, foldTokens]
  rw [consumeContext, consumeTerm]
  simp [fromFrameState, termSlot, contextSlot, StackMachine.run, syntaxFrameMachine, StackMachine.branch]

private def unaryState (variableName : Bool) : Fin 37 :=
  if variableName then 8 else 7

private def unarySlot (variableName : Bool) (frames : Bits) : Bits :=
  if variableName then termSlot frames else typeSlot frames

private theorem reject_readout (fuel : Nat) (bits frames : Bits) :
    (fromFrameState fuel 28 bits frames).map Prod.fst ≠ some true := by
  cases fuel <;> simp [fromFrameState, StackMachine.run, syntaxFrameMachine]

private theorem accepting_unary (variableName : Bool) (fuel : Nat) (bits frames : Bits)
    (accepts : (fromFrameState fuel (unaryState variableName) bits frames).map Prod.fst =
      some true) :
    ∃ name rest remaining, bits = List.replicate name true ++ false :: rest ∧
      remaining + (name + 3) = fuel ∧
      (fromFrameState remaining 0 rest (unarySlot variableName frames)).map Prod.fst =
        some true := by
  induction fuel generalizing bits with
  | zero => exact (no_accept_at_zero _ _ _ accepts).elim
  | succ fuel ih =>
    cases bits with
    | nil =>
      have bad : (fromFrameState fuel 28 [] frames).map Prod.fst = some true := by
        cases variableName <;>
          simpa [unaryState, fromFrameState, StackMachine.run, syntaxFrameMachine,
            StackMachine.branch] using accepts
      exact False.elim (reject_readout fuel [] frames bad)
    | cons bit rest =>
      cases bit with
      | true =>
        have next : (fromFrameState fuel (unaryState variableName) rest frames).map Prod.fst =
            some true := by
          cases variableName <;>
            simpa [unaryState, fromFrameState, StackMachine.run, syntaxFrameMachine,
              StackMachine.branch] using accepts
        obtain ⟨name, tail, remaining, code, spent, read⟩ := ih rest next
        refine ⟨name + 1, tail, remaining, ?_, by omega, read⟩
        rw [code, List.replicate_succ, List.cons_append]
      | false =>
        cases fuel with
        | zero =>
          cases variableName <;>
            simp [unaryState, fromFrameState, StackMachine.run, syntaxFrameMachine,
              StackMachine.branch] at accepts
        | succ fuel =>
          cases fuel with
          | zero =>
            cases variableName <;>
              simp [unaryState, fromFrameState, StackMachine.run, syntaxFrameMachine,
                StackMachine.branch] at accepts
          | succ remaining =>
            refine ⟨0, rest, remaining, rfl, rfl, ?_⟩
            cases variableName <;>
              simpa [unaryState, unarySlot, typeSlot, termSlot, fromFrameState,
                StackMachine.run, syntaxFrameMachine, StackMachine.branch] using accepts

/-- If the actual framing pass accepts from an atom or variable header,
it has found the terminating zero and continued at the next token with
the corresponding complete frame. -/
theorem framing_accepts_unary_header (variableName : Bool) (fuel : Nat) (payload frames : Bits)
    (accepts : (fromFrameState fuel 0 (false :: variableName :: false :: payload) frames).map
      Prod.fst = some true) :
    ∃ name rest remaining, payload = List.replicate name true ++ false :: rest ∧
      remaining + (name + 6) = fuel ∧
      (fromFrameState remaining 0 rest (unarySlot variableName frames)).map Prod.fst = some true := by
  cases fuel with
  | zero => exact (no_accept_at_zero _ _ _ accepts).elim
  | succ fuel =>
    cases fuel with
    | zero => simp [fromFrameState, StackMachine.run, syntaxFrameMachine, StackMachine.branch] at accepts
    | succ fuel =>
      cases fuel with
      | zero =>
        cases variableName <;>
          simp [fromFrameState, StackMachine.run, syntaxFrameMachine, StackMachine.branch] at accepts
      | succ fuel =>
        have next : (fromFrameState fuel (unaryState variableName) payload frames).map Prod.fst =
            some true := by
          cases variableName <;>
            simpa [unaryState, fromFrameState, StackMachine.run, syntaxFrameMachine,
              StackMachine.branch] using accepts
        obtain ⟨name, rest, remaining, code, spent, read⟩ :=
          accepting_unary variableName fuel payload frames next
        exact ⟨name, rest, remaining, code, by omega, read⟩

private def accepted (fuel : Nat) (input frames : Bits) : Prop :=
  (fromFrameState fuel 0 input frames).map Prod.fst = some true

private theorem missing_header (fuel : Nat) (bits frames : Bits)
    (nonempty : bits ≠ []) (short : bits.length < 3) : ¬ accepted fuel bits frames := by
  intro accept
  cases bits with
  | nil => exact nonempty rfl
  | cons a rest =>
    cases rest with
    | nil =>
      cases fuel with
      | zero => exact no_accept_at_zero _ _ _ accept
      | succ fuel =>
        cases fuel with
        | zero => cases a <;> simp [accepted, fromFrameState, StackMachine.run,
            syntaxFrameMachine, StackMachine.branch] at accept
        | succ fuel =>
          have reject : (fromFrameState fuel 28 [] frames).map Prod.fst = some true := by
            cases a <;> simpa [accepted, fromFrameState, StackMachine.run, syntaxFrameMachine,
              StackMachine.branch] using accept
          exact reject_readout fuel [] frames reject
    | cons b rest =>
      cases rest with
      | cons c rest => simp only [List.length_cons] at short; omega
      | nil =>
        cases fuel with
        | zero => exact no_accept_at_zero _ _ _ accept
        | succ fuel =>
          cases fuel with
          | zero => cases a <;> simp [accepted, fromFrameState, StackMachine.run,
              syntaxFrameMachine, StackMachine.branch] at accept
          | succ fuel =>
            cases fuel with
            | zero => cases a <;> cases b <;> simp [accepted, fromFrameState, StackMachine.run,
                syntaxFrameMachine, StackMachine.branch] at accept
            | succ fuel =>
              have reject : (fromFrameState fuel 28 [] frames).map Prod.fst = some true := by
                cases a <;> cases b <;> simpa [accepted, fromFrameState, StackMachine.run,
                  syntaxFrameMachine, StackMachine.branch] using accept
              exact reject_readout fuel [] frames reject

/-- Every accepting path either has reached the end or has consumed a complete
packet header. If a unary header occurs, its terminating zero is mandatory. -/
theorem framing_accepts_packet (fuel : Nat) (bits frames : Bits)
    (accept : accepted fuel bits frames) : bits = [] ∨
      ∃ token rest, bits = putToken token rest := by
  cases bits with
  | nil => exact Or.inl rfl
  | cons a bits =>
    cases bits with
    | nil => exact (missing_header fuel [a] frames (by simp) (by simp) accept).elim
    | cons b bits =>
      cases bits with
      | nil => exact (missing_header fuel [a, b] frames (by simp) (by simp) accept).elim
      | cons c bits =>
        right
        cases a <;> cases b <;> cases c
        · obtain ⟨name, rest, _, word, _, _⟩ := framing_accepts_unary_header false fuel bits frames accept
          exact ⟨.atom name, rest, by rw [unaryAtom, word]⟩
        · exact ⟨.arrow, bits, rfl⟩
        · obtain ⟨name, rest, _, word, _, _⟩ := framing_accepts_unary_header true fuel bits frames accept
          exact ⟨.var name, rest, by rw [unaryVar, word]⟩
        · exact ⟨.k, bits, rfl⟩
        · exact ⟨.s, bits, rfl⟩
        · exact ⟨.app, bits, rfl⟩
        · exact ⟨.emptyContext, bits, rfl⟩
        · exact ⟨.addAssumption, bits, rfl⟩

private inductive SyntaxFrame where
  | ty (a : Ty)
  | term (t : Term)
  | context (Γ : List Ty)

private def frameMarks : List SyntaxFrame → Bits
  | [] => []
  | .ty _ :: rest => typeSlot (frameMarks rest)
  | .term _ :: rest => termSlot (frameMarks rest)
  | .context _ :: rest => contextSlot (frameMarks rest)

private def frameTokens : SyntaxFrame → List Token
  | .ty a => tyTokens a
  | .term t => termTokens t
  | .context Γ => contextTokens Γ

private def prefixTokens : List SyntaxFrame → List Token
  | [] => []
  | frame :: rest => prefixTokens rest ++ frameTokens frame

private def frameStep : Token → List SyntaxFrame → Option (List SyntaxFrame)
  | .atom n, frames => some (.ty (.atom n) :: frames)
  | .var n, frames => some (.term (.var n) :: frames)
  | .arrow, .ty b :: .ty a :: frames => some (.ty (.arr a b) :: frames)
  | .k, .ty b :: .ty a :: frames => some (.term (.k a b) :: frames)
  | .s, .ty c :: .ty b :: .ty a :: frames => some (.term (.s a b c) :: frames)
  | .app, .term x :: .term f :: frames => some (.term (.app f x) :: frames)
  | .emptyContext, frames => some (.context [] :: frames)
  | .addAssumption, .ty a :: .context Γ :: frames => some (.context (a :: Γ) :: frames)
  | _, _ => none

private def packetCost : Token → Nat
  | .atom n | .var n => n + 6
  | .arrow | .k | .app => 9
  | .s => 11
  | .emptyContext => 4
  | .addAssumption => 7

private theorem frameStep_tokens (token : Token) (frames next : List SyntaxFrame)
    (step : frameStep token frames = some next) :
    prefixTokens next = prefixTokens frames ++ [token] := by
  cases token <;> simp only [frameStep] at step <;> (try split at step) <;> try contradiction
  all_goals
    obtain rfl := Option.some.inj step
    simp [prefixTokens, frameTokens, tyTokens, termTokens, contextTokens, List.append_assoc]

private theorem consumes_frame_step (token : Token) (frames next : List SyntaxFrame)
    (step : frameStep token frames = some next) (fuel : Nat) (tail : Bits) :
    fromFrameState (fuel + packetCost token) 0 (putToken token tail) (frameMarks frames) =
      fromFrameState fuel 0 tail (frameMarks next) := by
  cases token <;> simp only [frameStep] at step <;> (try split at step) <;> try contradiction
  all_goals
    obtain rfl := Option.some.inj step
    simp only [packetCost, frameMarks]
  · exact consumeAtom _ fuel tail _
  · exact consumeArrow fuel tail _
  · exact consumeVar _ fuel tail _
  · exact consumeK fuel tail _
  · exact consumeS fuel tail _
  · exact consumeApp fuel tail _
  · exact consumeEmpty fuel tail _
  · exact consumeAssumption fuel tail _

private theorem amount_accepted {fuel : Nat} {input frames : Bits}
    (h : accepted fuel input frames) :
    ∃ r, fromFrameState fuel 0 input frames = some (true, r) := by
  cases actual : fromFrameState fuel 0 input frames with
  | none => simp [accepted, actual] at h
  | some out =>
    rcases out with ⟨decision, registers⟩
    have yes : decision = true := by simpa only [accepted, actual, Option.map_some, Option.some.injEq] using h
    subst decision
    exact ⟨registers, rfl⟩

private theorem accepted_then {fuel : Nat} {input frames : Bits}
    (h : accepted fuel input frames) {more : Nat} (le : fuel ≤ more) : accepted more input frames := by
  obtain ⟨r, seen⟩ := amount_accepted h
  have run : fromFrameState more 0 input frames = some (true, r) :=
    StackMachine.run_mono syntaxFrameMachine le ⟨0, frameSlots input frames⟩ (true, r) seen
  unfold accepted
  rw [run] <;> rfl

private theorem accepting_frame_step (token : Token) (frames next : List SyntaxFrame)
    (step : frameStep token frames = some next) (fuel : Nat) (tail : Bits)
    (accept : accepted fuel (putToken token tail) (frameMarks frames)) :
    ∃ remaining, remaining < fuel ∧ accepted remaining tail (frameMarks next) := by
  have enough : packetCost token < fuel := by
    by_contra notEnough
    have acceptShort := accepted_then accept (Nat.le_of_not_gt notEnough)
    have exhausted : fromFrameState (packetCost token) 0 (putToken token tail) (frameMarks frames) = none := by
      have replay := consumes_frame_step token frames next step 0 tail
      rw [Nat.zero_add] at replay
      exact replay
    unfold accepted at acceptShort
    rw [exhausted] at acceptShort
    change (none : Option Bool) = some true at acceptShort
    cases acceptShort
  refine ⟨fuel - packetCost token, ?_, ?_⟩
  · have positive : 0 < packetCost token := by cases token <;> simp [packetCost]
    omega
  · rw [show fuel = (fuel - packetCost token) + packetCost token from by omega] at accept
    simpa only [accepted, consumes_frame_step token frames next step] using accept

private theorem rejected_never_accept (fuel test : Nat) (bits frames : Bits)
    (reject : (fromFrameState test 0 bits frames).map Prod.fst = some false) :
    ¬ accepted fuel bits frames := by
  intro yes
  obtain ⟨r, trueRun⟩ := amount_accepted yes
  cases observed : fromFrameState test 0 bits frames with
  | none => simp [observed] at reject
  | some result =>
    have same := StackMachine.run_deterministic syntaxFrameMachine ⟨0, frameSlots bits frames⟩ trueRun observed
    rw [← same] at observed
    simp [observed] at reject

private theorem rejected_frame_step (token : Token) (frames : List SyntaxFrame) (tail : Bits)
    (error : frameStep token frames = none) :
    (fromFrameState 12 0 (putToken token tail) (frameMarks frames)).map Prod.fst = some false := by
  cases token with
  | atom n => simp [frameStep] at error
  | var n => simp [frameStep] at error
  | emptyContext => simp [frameStep] at error
  | arrow | k =>
    cases frames with
    | nil => rfl
    | cons head rest =>
      cases head with
      | ty b =>
        cases rest with
        | nil => rfl
        | cons prev rest => cases prev <;> first | rfl | simp [frameStep] at error
      | term | context => rfl
  | s =>
    cases frames with
    | nil => rfl
    | cons top rest =>
      cases top with
      | ty c =>
        cases rest with
        | nil => rfl
        | cons mid rest =>
          cases mid with
          | ty b =>
            cases rest with
            | nil => rfl
            | cons prev rest => cases prev <;> first | rfl | simp [frameStep] at error
          | term | context => rfl
      | term | context => rfl
  | app =>
    cases frames with
    | nil => rfl
    | cons head rest =>
      cases head with
      | term x =>
        cases rest with
        | nil => rfl
        | cons prev rest => cases prev <;> first | rfl | simp [frameStep] at error
      | ty | context => rfl
  | addAssumption =>
    cases frames with
    | nil => rfl
    | cons head rest =>
      cases head with
      | ty a =>
        cases rest with
        | nil => rfl
        | cons prev rest => cases prev <;> first | rfl | simp [frameStep] at error
      | term | context => rfl

private theorem accepting_end (fuel : Nat) (frames : List SyntaxFrame)
    (accept : accepted fuel [] (frameMarks frames)) :
    ∃ Γ t, frames = [.term t, .context Γ] := by
  cases frames with
  | nil => exact (rejected_never_accept fuel 7 [] _ rfl accept).elim
  | cons head rest =>
    cases head with
    | ty | context => exact (rejected_never_accept fuel 7 [] _ rfl accept).elim
    | term t =>
      cases rest with
      | nil => exact (rejected_never_accept fuel 7 [] _ rfl accept).elim
      | cons prev rest =>
        cases prev with
        | ty | term => exact (rejected_never_accept fuel 7 [] _ rfl accept).elim
        | context Γ =>
          cases rest with
          | nil => exact ⟨Γ, t, rfl⟩
          | cons head tail =>
            cases head <;> exact (rejected_never_accept fuel 7 [] _ rfl accept).elim

private theorem accepted_input (fuel : Nat) (bits : Bits) (frames : List SyntaxFrame)
    (accept : accepted fuel bits (frameMarks frames)) :
    ∃ Γ t, (prefixTokens frames).foldr putToken bits = encodeInput Γ t := by
  induction fuel using Nat.strongRecOn generalizing bits frames with
  | ind fuel ih =>
    rcases framing_accepts_packet fuel bits (frameMarks frames) accept with empty | ⟨token, tail, packet⟩
    · subst bits
      obtain ⟨Γ, t, rfl⟩ := accepting_end fuel frames accept
      exact ⟨Γ, t, by simp only [encodeInput, prefixTokens, frameTokens, List.nil_append,
        putTokens_eq_foldr]⟩
    · subst bits
      cases next : frameStep token frames with
      | none =>
        exact (rejected_never_accept fuel 12 _ _ (rejected_frame_step token frames tail next) accept).elim
      | some after =>
        obtain ⟨remaining, smaller, continued⟩ := accepting_frame_step token frames after next fuel tail accept
        obtain ⟨Γ, t, accepted⟩ := ih remaining smaller tail after continued
        refine ⟨Γ, t, ?_⟩
        rw [frameStep_tokens token frames after next, foldTokens] at accepted
        exact accepted

/-- The physical framing pass accepts exactly the words that the existing
codec can decode. The proof reconstructs the original word from the stack
of completed syntax frames and the packets actually consumed. -/
theorem framing_accepts_iff_decode (input : Bits) :
    (∃ fuel out, StackMachine.runInput syntaxFrameMachine fuel input = some (true, out)) ↔
      ∃ Γ t, decodeInput input = some (Γ, t) := by
  constructor
  · rintro ⟨fuel, out, acceptedRun⟩
    have read : accepted fuel input [] := by
      have same : fromFrameState fuel 0 input [] = StackMachine.runInput syntaxFrameMachine fuel input := rfl
      unfold accepted
      rw [same, acceptedRun] <;> rfl
    obtain ⟨Γ, t, restored⟩ := accepted_input fuel input [] read
    change input = encodeInput Γ t at restored
    exact ⟨Γ, t, (decodeInput_exact input Γ t).mpr restored⟩
  · rintro ⟨Γ, t, decoded⟩
    rw [(decodeInput_exact input Γ t).mp decoded]
    obtain ⟨fuel, got⟩ := framing_accepts_encoding Γ t
    exact ⟨fuel, _, got⟩

/-- A malformed input causes a real rejecting halt within the certified
framing budget. Rejection does not consume the exhaustion value. -/
theorem framing_rejects_malformed (input : Bits) (invalid : decodeInput input = none) :
    ∃ out, StackMachine.runInput syntaxFrameMachine (16 * input.length + 8) input = some (false, out) := by
  obtain ⟨⟨decision, out⟩, ran⟩ := syntaxFrameMachine_total input
  cases decision with
  | false => exact ⟨out, ran⟩
  | true =>
    obtain ⟨Γ, t, decoded⟩ := (framing_accepts_iff_decode input).mp ⟨_, out, ran⟩
    rw [invalid] at decoded
    cases decoded

private def framingOp : StackMachine.Instruction 1 36 → StackProgram.Op 1 (Fin 37)
  | .halt b => .halt b
  | .goto q => .goto q
  | .push j b q => .push j b q
  | .pop j e z o => .pop j e z o
  | .peek j e z o => .peek j e z o

private def framingProgram : StackProgram.Program 1 (Fin 37) :=
  ⟨0, fun state => framingOp (syntaxFrameMachine.code state)⟩

private theorem framingProgram_code :
    (fun state : Fin 37 => StackProgram.compileOp (StackProgram.Encoding.fin 36)
      (framingOp (syntaxFrameMachine.code state))) = syntaxFrameMachine.code := by
  funext state
  cases syntaxFrameMachine.code state <;> rfl

def preflightSlots (input copy scratch : Bits) : StackMachine.Registers 2 :=
  ![input, copy, scratch]

private abbrev copySlots := preflightSlots

private def framingRegisters (j : Fin 2) : Fin 3 := j.succ

private theorem framingRegisters_injective : Function.Injective framingRegisters := by
  intro a b h
  apply Fin.ext
  have value := congrArg Fin.val h
  change a.val + 1 = b.val + 1 at value
  omega

private def preflightProgram := StackProgram.seq (StackWords.copy (k := 2) 0 1 2)
  (StackFrame.lift framingRegisters framingProgram)

private def preflightEncoding := StackProgram.Encoding.sum StackWords.copyMapEncoding
  (StackProgram.Encoding.fin 36)

/-- The preflight checks the original framing on a copy of the input.
Register zero retains the complete input for the subsequent type checker. -/
def preflight : StackMachine.Machine := StackProgram.compile preflightProgram preflightEncoding

private theorem framing_after_copy (input : Bits) :
    StackFrame.pull framingRegisters (copySlots input input []) = frameSlots input [] := by
  funext j
  fin_cases j <;> rfl

private theorem preflight_join (input : Bits) (time : Nat) (decision : Bool)
    (output : StackMachine.Registers 1)
    (ran : StackMachine.runInput syntaxFrameMachine time input = some (decision, output)) :
    ∃ elapsed final, elapsed ≤ 5 * input.length + 6 + time ∧
      StackMachine.runInput preflight elapsed input = some (decision, final) ∧
      final 0 = input ∧ StackFrame.pull framingRegisters final = output := by
  have compiled : StackMachine.run (StackProgram.compile framingProgram (StackProgram.Encoding.fin 36))
      time ⟨0, frameSlots input []⟩ = some (decision, output) := by
    let observe (code : Fin 37 → StackMachine.Instruction 1 36) :
        Option (Bool × StackMachine.Registers 1) :=
      StackMachine.run ⟨1, 36, 0, code⟩ time ⟨0, frameSlots input []⟩
    have same := congrArg observe framingProgram_code
    change observe syntaxFrameMachine.code = some (decision, output) at ran
    exact same.trans ran
  have framed : StackProgram.run framingProgram time 0 (frameSlots input []) = some (decision, output) :=
    (StackProgram.compile_run framingProgram (StackProgram.Encoding.fin 36) time 0 _).symm.trans compiled
  obtain ⟨steps, fits, step⟩ := StackProgram.run_exists_exec framingProgram time 0 _ _ framed
  obtain ⟨final, lifted, results, kept⟩ := StackFrame.exec_lift framingRegisters
    framingRegisters_injective framingProgram step (copySlots input input []) (framing_after_copy input)
  have duplicate : StackProgram.Exec (StackWords.copy (k := 2) 0 1 2) (.inl false)
      (copySlots input [] []) (5 * input.length + 6) (true, copySlots input input []) := by
    have init := StackWords.exec_copy (k := 2) 0 1 2 (by decide) (by decide) (by decide)
      (copySlots input [] []) rfl
    have source : copySlots input [] [] 0 = input := rfl
    have destination : copySlots input [] [] 1 = [] := rfl
    have updated : StackMachine.set (copySlots input [] []) 1 input = copySlots input input [] := by
      funext j
      fin_cases j <;> rfl
    rw [source, destination, updated] at init
    simpa only [List.length_nil, Nat.zero_add] using init
  have exactRun := StackProgram.compile_exec preflightEncoding (StackProgram.exec_seq _ _ duplicate lifted)
  refine ⟨5 * input.length + 6 + steps, final, by omega, ?_, ?_, results⟩
  · have registers : (StackMachine.initial preflight input).registers = copySlots input [] [] := by
      funext slot
      fin_cases slot <;> rfl
    have initial : StackMachine.initial preflight input =
        ⟨preflightEncoding.encode (.inl (.inl false)), copySlots input [] []⟩ := by
      change (⟨preflightEncoding.encode (.inl (.inl false)),
        (StackMachine.initial preflight input).registers⟩ : StackMachine.Config preflight) = _
      rw [registers]
    change StackMachine.run preflight _ (StackMachine.initial preflight input) = _
    rw [initial]
    exact exactRun
  · exact kept 0 (by intro j; fin_cases j <;> decide)

/-- On each finite input the actual preflight terminates within the
indicated stack budget. Its Boolean is the grammar decision, and the
complete input is still in register zero even on malformed input. -/
theorem preflight_run (input : Bits) :
    ∃ steps decision out, steps ≤ 21 * input.length + 14 ∧
      StackMachine.runInput preflight steps input = some (decision, out) ∧
      out 0 = input ∧ (decision = true ↔ ∃ Γ t, decodeInput input = some (Γ, t)) := by
  let fuel := 16 * input.length + 8
  obtain ⟨⟨decision, frames⟩, ran⟩ := syntaxFrameMachine_total input
  change StackMachine.runInput syntaxFrameMachine fuel input = some (decision, frames) at ran
  obtain ⟨used, out, le, hrun, kept, _⟩ := preflight_join input fuel decision frames ran
  refine ⟨used, decision, out, by simp only [fuel] at le; omega, hrun, kept, ?_⟩
  constructor
  · intro yes
    subst decision
    exact (framing_accepts_iff_decode input).mp ⟨fuel, frames, ran⟩
  · intro decoded
    obtain ⟨time, other, accepts⟩ := (framing_accepts_iff_decode input).mpr decoded
    exact congrArg Prod.fst (StackMachine.run_deterministic syntaxFrameMachine
      (StackMachine.initial syntaxFrameMachine input) ran accepts)

/-- A grammar-valid stream reaches the next phase with the original
input and both grammar registers empty. -/
theorem preflight_accepts_and_clears (Γ : List Ty) (t : Term) :
    ∃ steps, steps ≤ 21 * (encodeInput Γ t).length + 14 ∧
      StackMachine.runInput preflight steps (encodeInput Γ t) =
        some (true, copySlots (encodeInput Γ t) [] []) := by
  let input := encodeInput Γ t
  obtain ⟨time, shape⟩ := framing_accepts_encoding Γ t
  obtain ⟨elapsed, actual, _, ran, kept, framed⟩ := preflight_join input time true _ shape
  have full : actual = copySlots input [] [] := by
    funext j
    fin_cases j
    · exact kept
    · exact congrFun framed (0 : Fin 2)
    · exact congrFun framed (1 : Fin 2)
  have accepted := ran
  rw [full] at accepted
  obtain ⟨steps, decision, out, bound, replay, _, _⟩ := preflight_run input
  have same := StackMachine.run_deterministic preflight (StackMachine.initial preflight input)
    replay accepted
  exact ⟨steps, bound, replay.trans (congrArg some same)⟩

/-- The preflight's ordinary one-tape compiler uses 2171 control states.
The halt retains the original input and reports its exact grammar decision. -/
theorem preflight_word_halt (input : Bits) :
    let fits : (StackCompile.compile preflight).states + 1 ≤ 4096 := by decide +kernel
    (StackCompile.compile preflight).states + 1 = 2171 ∧
      ∃ steps tape decision, steps ≤ StackCompile.budget preflight input.length (21 * input.length + 14) ∧
        WordNetwork.run (WordNetwork.compile (StackCompile.compile preflight) fits) steps
          (WordNetwork.initial (WordNetwork.compile (StackCompile.compile preflight) fits) input) =
            some (.inr (decision, WordNetwork.encodeTape tape)) ∧
        tape.output = input ∧ (WordNetwork.encodeTape tape).size ≤ input.length + 2 * steps ∧
        (decision = true ↔ ∃ Γ t, decodeInput input = some (Γ, t)) := by
  intro fits
  refine ⟨by decide +kernel, ?_⟩
  obtain ⟨used, decision, out, le, ran, content, exactGrammar⟩ := preflight_run input
  obtain ⟨time, tape, htime, halt, read, space⟩ :=
    run_word_network preflight used input fits (decision, out) ran
  refine ⟨time, tape, decision, le_trans htime ?_, halt, read.trans content, space, exactGrammar⟩
  exact StackCompile.budget_mono preflight input.length le

end D5.S0.Rewriting.TypedSKSyntaxInput
