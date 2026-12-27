/- GID: D5/S0/Rewriting/TypedSKCheckRouting
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKCheckRouting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The assembled typed SK control graph and exact syntax, context and application walks. -/

import D5.S0.Rewriting.TypedSKSyntaxInput
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKCheckMachine

open Complexity
open D5.S0.Rewriting.TypedSKStackCompile

abbrev Stacks := 7

inductive Phase where
  | preflight | header | atom | arrow | variable | k | s | app | assumptions | result
  | rejected | malformed | splitEntry | split | route
  | saveA | saveB | saveC | mode | recipeK | recipeS | build
  | copyA | restoreA | copyB | restoreB | copyC | restoreC | clear

def Phase.ordinal : Phase → Nat
  | .preflight => 0
  | .header => 1
  | .atom => 2
  | .arrow => 3
  | .variable => 4
  | .app => 5
  | .assumptions => 6
  | .result => 7
  | .rejected => 8
  | .malformed => 9
  | .k => 10
  | .s => 11
  | .splitEntry => 12
  | .split => 13
  | .route => 14
  | .saveA => 15
  | .saveB => 16
  | .saveC => 17
  | .mode => 18
  | .recipeK => 19
  | .recipeS => 20
  | .build => 21
  | .copyA => 22
  | .restoreA => 23
  | .copyB => 24
  | .restoreB => 25
  | .copyC => 26
  | .restoreC => 27
  | .clear => 28

private inductive Address where
  | current (offset : Nat)
  | enter (phase : Phase)

private structure Block where
  start : Nat
  code : List (StackProgram.Op Stacks Address)

private def segment {k : Nat} {L : Type} (registers : Fin (k + 1) → Fin (Stacks + 1))
    (program : StackProgram.Program k L) (encoding : StackProgram.Encoding L)
    (route : Bool → StackProgram.Op Stacks Address) : Block :=
  let remapped := StackFrame.lift registers program
  ⟨(encoding.encode remapped.start).val, List.ofFn fun q =>
    StackProgram.mapOp (fun label => .current (encoding.encode label).val) route
      (remapped.code (encoding.decode q))⟩

private def asOp {k n : Nat} :
    StackMachine.Instruction k n → StackProgram.Op k (Fin (n + 1))
  | .halt decision => .halt decision
  | .goto next => .goto next
  | .push r b next => .push r b next
  | .pop r e z o => .pop r e z o
  | .peek r e z o => .peek r e z o

def asProgram (m : StackMachine.Machine) :
    StackProgram.Program m.stacks (Fin (m.states + 1)) :=
  ⟨m.start, fun q => asOp (m.code q)⟩

private theorem asOp_compileOp {k n : Nat} (op : StackProgram.Op k (Fin (n + 1))) :
    asOp (StackProgram.compileOp (.fin n) op) = op := by
  cases op <;> rfl

theorem op_eq_of_compiled_eq {k n : Nat} {left right : StackProgram.Op k (Fin (n + 1))}
    (h : StackProgram.compileOp (.fin n) left = StackProgram.compileOp (.fin n) right) :
    left = right :=
  (asOp_compileOp left).symm.trans
    ((congrArg (asOp (k := k) (n := n)) h).trans (asOp_compileOp right))

private def returnHeader : Bool → StackProgram.Op Stacks Address
  | true => .goto (.enter .header)
  | false => .goto (.enter .rejected)

private def header : Block :=
  let bad := Address.enter .rejected
  ⟨0, [
    .pop 0 (.enter .result) (.current 1) (.current 2),
    .pop 0 bad (.current 3) (.current 4),
    .pop 0 bad (.current 5) (.current 6),
    .pop 0 bad (.enter .atom) (.enter .arrow),
    .pop 0 bad (.enter .variable) (.enter .k),
    .pop 0 bad (.enter .s) (.enter .app),
    .pop 0 bad (.enter .header) (.enter .assumptions)]⟩

private def variableBlock : Block :=
  segment id
    (StackProgram.seq (StackFrame.lift ![0, 2] (readUnaryPayload false))
      (StackFrame.lift ![1, 2, 6, 7] contextVariableProgram))
    (.sum (.fin 5) (.sum (.fin 14) (.sum (.fin 12) (.fin 3)))) returnHeader

private def resultBlock : Block :=
  let deliverInput := StackProgram.seq (StackWords.transfer (k := Stacks) 2 3)
    (StackWords.transfer 3 0)
  segment id (StackProgram.seq deliverInput (StackFrame.lift ![0, 3, 4] typeResultProgram))
    (.sum (.sum (.fin 3) (.fin 3)) (.sum (.fin 15) (.sum (.fin 3) .bool)))
    (fun b => if b then .halt true else .goto (.enter .rejected))

private def errorBlock (malformed : Bool) : Block :=
  ⟨0, [.pop 0 (.current 1) (.current 0) (.current 0),
    .push 0 (!malformed) (.current 2), .push 0 false (.current 3), .halt false]⟩

private def loadControl (next : Phase) (bits : List Bool) : Block :=
  ⟨0, bits.reverse.zipIdx.map fun (bit, i) =>
    .push 7 bit (if i + 1 = bits.length then .enter next else .current (i + 1))⟩

private def markedSplit : Block :=
  let route : Bool → StackProgram.Op Stacks Address :=
    fun ok => .goto (.enter (if ok then .route else .rejected))
  segment ![2, 6, 7] delimitedTypeSegment (.fin 11) route

private def annotationRoute : Block :=
  let bad := Address.enter .rejected
  ⟨0, [.pop 7 bad (.current 1) (.current 2),
    .pop 7 bad (.enter .saveA) (.enter .saveB), .pop 7 bad (.enter .saveC) bad]⟩

private def transferBlock (src dst : Fin (Stacks + 1)) (next : Phase) : Block :=
  ⟨0, [.pop src (.enter next) (.current 1) (.current 2),
    .push dst false (.current 0), .push dst true (.current 0)]⟩

private def constructorRecipe (operations : List (Fin 4)) : Block :=
  loadControl .build (operations.flatMap fun op => [decide (2 ≤ op.val), decide (op.val % 2 = 1)])

private def recipeDispatch : Block :=
  let bad := Address.enter .rejected
  ⟨0, [.pop 7 (.enter .clear) (.current 1) (.current 2),
    .pop 7 bad (.enter .copyA) (.enter .copyB), .pop 7 bad (.enter .copyC) (.current 3),
    .push 2 true (.current 0)]⟩

private def restoreAnnotation (slot : Fin (Stacks + 1)) : Block :=
  ⟨0, [.pop 6 (.enter .build) (.current 1) (.current 3),
    .push slot false (.current 2), .push 2 false (.current 0),
    .push slot true (.current 4), .push 2 true (.current 0)]⟩

private def clearAnnotations : Block :=
  ⟨0, [.pop 3 (.current 1) (.current 0) (.current 0),
    .pop 4 (.current 2) (.current 1) (.current 1), .pop 5 (.enter .header) (.current 2) (.current 2)]⟩

private def blocks : List Block :=
  let grammar := TypedSKSyntaxInput.preflight
  [segment ![0, 6, 7] (asProgram grammar) (.fin grammar.states)
      (fun b => .goto (.enter (if b then .header else .malformed))),
    header,
    segment ![0, 2] (readUnaryPayload true) (.fin 5) returnHeader,
    segment ![2, 3, 4, 6] typeArrowProgram
      (.sum (.fin 11) (.sum (.fin 11) (.sum (.fin 3) (.sum (.fin 3) .bool)))) returnHeader,
    variableBlock,
    segment ![2, 3, 4, 6] typeStackApply
      (.sum (.fin 11) (.sum (.fin 3) (.fin 12))) returnHeader,
    segment ![2, 1, 6] contextBindProgram (.sum (.fin 3) (.fin 6)) returnHeader,
    resultBlock, errorBlock false, errorBlock true,
    loadControl .splitEntry [false, true, false, false],
    loadControl .splitEntry [true, false, false, true, false, false],
    ⟨0, [.push 7 false (.enter .split)]⟩, markedSplit, annotationRoute,
    transferBlock 6 3 .mode, transferBlock 6 4 .splitEntry, transferBlock 6 5 .splitEntry,
    ⟨0, [.peek 5 (.enter .recipeK) (.enter .recipeS) (.enter .recipeS)]⟩,
    constructorRecipe [0, 1, 3, 0, 3], constructorRecipe [2, 0, 3, 1, 0, 3, 3, 2, 1, 3, 0, 3, 3],
    recipeDispatch,
    transferBlock 3 6 .restoreA, restoreAnnotation 3,
    transferBlock 4 6 .restoreB, restoreAnnotation 4,
    transferBlock 5 6 .restoreC, restoreAnnotation 5, clearAnnotations]

def baseAddress (phase : Nat) : Nat :=
  ((blocks.take phase).map fun block => block.code.length).sum

def entry (phase : Phase) : Nat :=
  baseAddress phase.ordinal + (blocks[phase.ordinal]?.map Block.start).getD 0

def emitted : List (StackProgram.Op Stacks Nat) :=
  blocks.zipIdx.flatMap fun (block, index) =>
    block.code.map (StackProgram.mapOp (fun address => match address with
      | .current offset => baseAddress index + offset
      | .enter phase => entry phase) StackProgram.Op.halt)

-- Keep the label bound independent of the instruction list during elaboration.
def states : Nat := 314

private theorem rejected_in_range : entry .rejected < states + 1 := by
  decide +kernel

def stateIndex (q : Nat) : Fin (states + 1) :=
  if h : q < states + 1 then ⟨q, h⟩ else ⟨entry .rejected, rejected_in_range⟩

def virtualProgram : StackProgram.Program Stacks (Fin (states + 1)) :=
  ⟨stateIndex (entry .preflight), fun q =>
    StackProgram.mapOp stateIndex StackProgram.Op.halt (emitted[q.val]?.getD (.halt false))⟩

-- The most frequently accessed scratch registers sit near the tape head.
-- Input and result remain in register zero.
def physicalSlots : Fin (Stacks + 1) → Fin (Stacks + 1) :=
  ![0, 6, 3, 4, 5, 7, 2, 1]

def place (phase : Phase) {n : Nat} (q : Fin n) : Fin (states + 1) :=
  stateIndex (baseAddress phase.ordinal + q.val)

theorem routed_next {L : Type} (body : StackProgram.Program Stacks L)
    (address : L → Fin (states + 1)) (onHalt : Bool → StackProgram.Op Stacks (Fin (states + 1)))
    (atCode : ∀ q, virtualProgram.code (address q) =
      StackProgram.mapOp address onHalt (body.code q)) :
    ∀ q r next r', StackProgram.step body q r = .inr (next, r') →
      StackProgram.step virtualProgram (address q) r = .inr (address next, r') := by
  intro q r next r' step
  simp only [StackProgram.step, atCode]
  cases h : body.code q <;>
    simp only [StackProgram.step, h, Sum.inr.injEq, reduceCtorEq,
      Prod.mk.injEq, StackProgram.mapOp, StackProgram.branch_map] at step ⊢
  all_goals exact ⟨congrArg address step.1, step.2⟩

abbrev Label := Fin (states + 1)
abbrev Registers := StackMachine.Registers Stacks

inductive Walk : Label → Registers → Nat → Label → Registers → Prop where
  | same (q : Label) (r : Registers) : Walk q r 0 q r
  | next {q next done : Label} {r r' out : Registers} {ticks : Nat}
      (edge : StackProgram.step virtualProgram q r = .inr (next, r'))
      (rest : Walk next r' ticks done out) : Walk q r (ticks + 1) done out

theorem Walk.link {a b c : Label} {r s t : Registers} {p q : Nat}
    (first : Walk a r p b s) (second : Walk b s q c t) :
    Walk a r (p + q) c t := by
  induction first with
  | same => simpa only [Nat.zero_add] using second
  | next edge _ ih =>
    simpa only [Nat.add_right_comm] using Walk.next edge (ih second)

theorem routed_walk {L : Type} (body : StackProgram.Program Stacks L)
    (address : L → Label) (after : Bool → Label)
    (atCode : ∀ q, virtualProgram.code (address q) =
      StackProgram.mapOp address (fun b => .goto (after b)) (body.code q))
    {q : L} {r out : Registers} {time : Nat} {decision : Bool}
    (ran : StackProgram.Exec body q r time (decision, out)) :
    Walk (address q) r time (after decision) out := by
  generalize h : (decision, out) = result at ran
  induction ran with
  | @halt q r result stopped =>
    cases h
    apply Walk.next _ (Walk.same _ _)
    cases code : body.code q <;>
      simp only [StackProgram.step, code, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq] at stopped
    obtain ⟨rfl, rfl⟩ := stopped
    simp only [StackProgram.step, atCode, code, StackProgram.mapOp]
  | next edge _ ih =>
    exact Walk.next (routed_next body address _ atCode _ _ _ _ edge) (ih h)

def phaseEntry (p : Phase) : Label := stateIndex (entry p)

private def onPacketResult (decision : Bool) : Label :=
  phaseEntry (if decision then .header else .rejected)

def frame (input context types : List Bool) : Registers :=
  ![input, context, types, [], [], [], [], []]

def headerTarget : Bool → Bool → Bool → Phase
  | false, false, false => .atom
  | false, false, true => .arrow
  | false, true, false => .variable
  | false, true, true => .k
  | true, false, false => .s
  | true, false, true => .app
  | true, true, false => .header
  | true, true, true => .assumptions

private def firstBit (a : Bool) : Fin 7 := if a then 2 else 1
private def secondBit (a b : Bool) : Fin 7 :=
  if a then (if b then 6 else 5) else (if b then 4 else 3)

private theorem header_code_first :
    virtualProgram.code (phaseEntry .header) =
      .pop 0 (phaseEntry .result) (place .header (firstBit false)) (place .header (firstBit true)) := by
  apply op_eq_of_compiled_eq
  decide +kernel

private theorem header_code_second (a : Bool) :
    virtualProgram.code (place .header (firstBit a)) =
      .pop 0 (phaseEntry .rejected) (place .header (secondBit a false))
        (place .header (secondBit a true)) := by
  cases a <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem header_code_third (a b : Bool) :
    virtualProgram.code (place .header (secondBit a b)) =
      .pop 0 (phaseEntry .rejected) (phaseEntry (headerTarget a b false))
        (phaseEntry (headerTarget a b true)) := by
  cases a <;> cases b <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem frame_set_input (input next context types : List Bool) :
    StackMachine.set (frame input context types) 0 next = frame next context types := by
  funext i
  fin_cases i <;> rfl

private theorem frame_set_type (input context types next : List Bool) :
    StackMachine.set (frame input context types) 2 next = frame input context next := by
  funext i
  fin_cases i <;> rfl

theorem header_walk (a b c : Bool) (input context types : List Bool) :
    Walk (phaseEntry .header) (frame (a :: b :: c :: input) context types) 3
      (phaseEntry (headerTarget a b c)) (frame input context types) := by
  have one : StackProgram.step virtualProgram (phaseEntry .header)
      (frame (a :: b :: c :: input) context types) =
        .inr (place .header (firstBit a), frame (b :: c :: input) context types) := by
    rw [StackProgram.step, header_code_first]
    cases a
    · change Sum.inr (place .header (firstBit false),
        StackMachine.set (frame (false :: b :: c :: input) context types) 0 (b :: c :: input)) = _
      rw [frame_set_input]
    · change Sum.inr (place .header (firstBit true),
        StackMachine.set (frame (true :: b :: c :: input) context types) 0 (b :: c :: input)) = _
      rw [frame_set_input]
  have two : StackProgram.step virtualProgram (place .header (firstBit a))
      (frame (b :: c :: input) context types) =
        .inr (place .header (secondBit a b), frame (c :: input) context types) := by
    rw [StackProgram.step, header_code_second]
    cases b
    · change Sum.inr (place .header (secondBit a false),
        StackMachine.set (frame (false :: c :: input) context types) 0 (c :: input)) = _
      rw [frame_set_input]
    · change Sum.inr (place .header (secondBit a true),
        StackMachine.set (frame (true :: c :: input) context types) 0 (c :: input)) = _
      rw [frame_set_input]
  have three : StackProgram.step virtualProgram (place .header (secondBit a b))
      (frame (c :: input) context types) =
        .inr (phaseEntry (headerTarget a b c), frame input context types) := by
    rw [StackProgram.step, header_code_third]
    cases c
    · change Sum.inr (phaseEntry (headerTarget a b false),
        StackMachine.set (frame (false :: input) context types) 0 input) = _
      rw [frame_set_input]
    · change Sum.inr (phaseEntry (headerTarget a b true),
        StackMachine.set (frame (true :: input) context types) 0 input) = _
      rw [frame_set_input]
  exact .next one (.next two (.next three (.same _ _)))

theorem header_at_end (context types : List Bool) :
    Walk (phaseEntry .header) (frame [] context types) 1
      (phaseEntry .result) (frame [] context types) := by
  apply Walk.next _ (.same _ _)
  rw [StackProgram.step, header_code_first]
  change Sum.inr (phaseEntry .result, StackMachine.set (frame [] context types) 0 []) = _
  rw [frame_set_input]

private def atomRegisters : Fin 2 → Fin (Stacks + 1) := ![0, 2]

private def atomProgram : StackProgram.Program Stacks (Fin 6) :=
  StackFrame.lift atomRegisters (readUnaryPayload true)

private theorem atom_code (q : Fin 6) :
    virtualProgram.code (place .atom q) =
      StackProgram.mapOp (place .atom) (fun b => .goto (onPacketResult b)) (atomProgram.code q) := by
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem atom_walk (name : Nat) (input context types : List Bool) :
    ∃ time, time ≤ 2 * name + 4 ∧ Walk (phaseEntry .atom)
      (frame (List.replicate name true ++ false :: input) context types) time
      (phaseEntry .header) (frame input context (typePrefix (.atom name) ++ types)) := by
  have run := readUnary_atom name input types
  obtain ⟨time, bound, small⟩ := StackProgram.run_exists_exec _ _ _ _ _ run
  let inFrame := frame (List.replicate name true ++ false :: input) context types
  have injective : Function.Injective atomRegisters := by decide +kernel
  have project : StackFrame.pull atomRegisters inFrame =
      pairRegisters (List.replicate name true ++ false :: input) types := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨result, trace, observed, retained⟩ :=
    StackFrame.exec_lift atomRegisters injective (readUnaryPayload true) small inFrame project
  have exactFrame : result = frame input context (typePrefix (.atom name) ++ types) := by
    funext i
    fin_cases i
    · exact congrFun observed 0
    · exact retained 1 (by intro j; fin_cases j <;> decide)
    · exact congrFun observed 1
    all_goals apply retained <;> intro j <;> fin_cases j <;> decide
  rw [exactFrame] at trace
  exact ⟨time, bound, routed_walk atomProgram (place .atom) onPacketResult atom_code trace⟩

private def arrowRegisters : Fin 4 → Fin (Stacks + 1) := ![2, 3, 4, 6]

private abbrev ArrowControl := Fin 12 ⊕ (Fin 12 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ Bool)))

private def arrowEncoding : StackProgram.Encoding ArrowControl :=
  .sum (.fin 11) (.sum (.fin 11) (.sum (.fin 3) (.sum (.fin 3) .bool)))

private def arrowProgram : StackProgram.Program Stacks ArrowControl :=
  StackFrame.lift arrowRegisters typeArrowProgram

private def arrowLabel (q : ArrowControl) : Label := place .arrow (arrowEncoding.encode q)

private theorem arrow_code_raw (q : Fin 34) :
    virtualProgram.code (place .arrow q) =
      StackProgram.mapOp arrowLabel (fun b => .goto (onPacketResult b))
        (arrowProgram.code (arrowEncoding.decode q)) := by
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem arrow_code (q : ArrowControl) :
    virtualProgram.code (arrowLabel q) =
      StackProgram.mapOp arrowLabel (fun b => .goto (onPacketResult b))
        (arrowProgram.code q) := by
  have operation := arrow_code_raw (arrowEncoding.encode q)
  rw [arrowEncoding.decode_encode q] at operation
  exact operation

private theorem arrow_walk (a b : TypedSK.Ty) (input context types : List Bool) :
    ∃ time, time ≤ prefixCost a + prefixCost b + 2 * ((typePrefix a).length +
      (typePrefix b).length) + 12 ∧
    Walk (phaseEntry .arrow) (frame input context (typePrefix b ++ (typePrefix a ++ types)))
      time (phaseEntry .header) (frame input context (typePrefix (.arr a b) ++ types)) := by
  obtain ⟨time, bound, small⟩ := typeArrow_exec a b types
  let base := frame input context (typePrefix b ++ (typePrefix a ++ types))
  have project : StackFrame.pull arrowRegisters base =
      arrowSlots (typePrefix b ++ (typePrefix a ++ types)) [] [] [] := by
    funext i
    fin_cases i <;> rfl
  have injective : Function.Injective arrowRegisters := by decide +kernel
  obtain ⟨result, trace, observed, retained⟩ :=
    StackFrame.exec_lift arrowRegisters injective typeArrowProgram small base project
  have exactFrame : result = frame input context (typePrefix (.arr a b) ++ types) := by
    funext i
    fin_cases i
    · exact retained 0 (by intro j; fin_cases j <;> decide)
    · exact retained 1 (by intro j; fin_cases j <;> decide)
    · exact congrFun observed 0
    · exact congrFun observed 1
    · exact congrFun observed 2
    · exact retained 5 (by intro j; fin_cases j <;> decide)
    · exact congrFun observed 3
    · exact retained 7 (by intro j; fin_cases j <;> decide)
  rw [exactFrame] at trace
  exact ⟨time, bound, routed_walk arrowProgram arrowLabel onPacketResult arrow_code trace⟩

def packets (tokens : List TypedSKCodec.Token) (tail : List Bool) : List Bool :=
  tokens.foldr TypedSKCodec.putToken tail

theorem packet_append (left right : List TypedSKCodec.Token) (tail : List Bool) :
    packets (left ++ right) tail = packets left (packets right tail) := by
  simp [packets, List.foldr_append]

theorem unary_atom_packet (name : Nat) (tail : List Bool) :
    TypedSKCodec.putToken (.atom name) tail =
      false :: false :: false :: (List.replicate name true ++ false :: tail) := by
  induction name with
  | zero => rfl
  | succ n ih =>
    have payload := congrArg (fun xs : List Bool => xs.drop 3) ih
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (fun xs : List Bool => false :: false :: false :: true :: xs) payload

def typeReadCost : TypedSK.Ty → Nat
  | .atom n => 2 * n + 7
  | .arr a b => typeReadCost a + typeReadCost b + prefixCost a + prefixCost b +
      2 * ((typePrefix a).length + (typePrefix b).length) + 15

theorem type_walk (ty : TypedSK.Ty) (input context types : List Bool) :
    ∃ time, time ≤ typeReadCost ty ∧
      Walk (phaseEntry .header) (frame (packets (TypedSKCodec.tyTokens ty) input) context types)
        time (phaseEntry .header) (frame input context (typePrefix ty ++ types)) := by
  induction ty generalizing input types with
  | atom name =>
    change ∃ time, time ≤ typeReadCost (.atom name) ∧
      Walk (phaseEntry .header)
        (frame (TypedSKCodec.putToken (.atom name) input) context types) time _ _
    rw [unary_atom_packet]
    let payload := List.replicate name true ++ false :: input
    obtain ⟨time, cost, parsed⟩ := atom_walk name input context types
    exact ⟨3 + time, by simp only [typeReadCost]; omega,
      (header_walk false false false payload context types).link parsed⟩
  | arr a b left right =>
    simp only [TypedSKCodec.tyTokens, packet_append]
    let tail := TypedSKCodec.putToken .arrow input
    obtain ⟨firstTime, firstBound, first⟩ := left (packets (TypedSKCodec.tyTokens b) tail) types
    obtain ⟨secondTime, secondBound, second⟩ := right tail (typePrefix a ++ types)
    have head := header_walk false false true input context (typePrefix b ++ (typePrefix a ++ types))
    obtain ⟨lastTime, lastBound, last⟩ := arrow_walk a b input context types
    exact ⟨_, by simp only [typeReadCost]; omega, first.link (second.link (head.link last))⟩

private def bindRegisters : Fin 3 → Fin (Stacks + 1) := ![2, 1, 6]
private def bindEncoding : StackProgram.Encoding (Fin 4 ⊕ Fin 7) := .sum (.fin 3) (.fin 6)
private def bindProgram : StackProgram.Program Stacks (Fin 4 ⊕ Fin 7) :=
  StackFrame.lift bindRegisters contextBindProgram
private def bindLabel (q : Fin 4 ⊕ Fin 7) : Label := place .assumptions (bindEncoding.encode q)

private theorem bind_code_raw (q : Fin 11) :
    virtualProgram.code (place .assumptions q) =
      StackProgram.mapOp bindLabel (fun b => .goto (onPacketResult b))
        (bindProgram.code (bindEncoding.decode q)) := by
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem bind_code (q : Fin 4 ⊕ Fin 7) :
    virtualProgram.code (bindLabel q) =
      StackProgram.mapOp bindLabel (fun b => .goto (onPacketResult b)) (bindProgram.code q) := by
  have operation := bind_code_raw (bindEncoding.encode q)
  rw [bindEncoding.decode_encode q] at operation
  exact operation

private theorem bind_walk (ty : TypedSK.Ty) (Γ : List TypedSK.Ty) (input : List Bool) :
    ∃ time, time ≤ 5 * (typePrefix ty).length + 5 ∧
      Walk (phaseEntry .assumptions) (frame input (contextBits Γ) (typePrefix ty))
        time (phaseEntry .header) (frame input (contextBits (ty :: Γ)) []) := by
  obtain ⟨time, bound, small⟩ := contextBind_exec ty Γ
  let inFrame := frame input (contextBits Γ) (typePrefix ty)
  have project : StackFrame.pull bindRegisters inFrame =
      segmentSlots (typePrefix ty) (contextBits Γ) [] := by
    funext i
    fin_cases i <;> rfl
  have injective : Function.Injective bindRegisters := by decide +kernel
  obtain ⟨result, trace, observed, retained⟩ :=
    StackFrame.exec_lift bindRegisters injective contextBindProgram small inFrame project
  have exactFrame : result = frame input (contextBits (ty :: Γ)) [] := by
    funext i
    fin_cases i
    · exact retained 0 (by intro j; fin_cases j <;> decide)
    · exact congrFun observed 1
    · exact congrFun observed 0
    · exact retained 3 (by intro j; fin_cases j <;> decide)
    · exact retained 4 (by intro j; fin_cases j <;> decide)
    · exact retained 5 (by intro j; fin_cases j <;> decide)
    · exact congrFun observed 2
    · exact retained 7 (by intro j; fin_cases j <;> decide)
  rw [exactFrame] at trace
  exact ⟨time, bound, routed_walk bindProgram bindLabel onPacketResult bind_code trace⟩

def contextReadCost : List TypedSK.Ty → Nat
  | [] => 3
  | a :: Γ => contextReadCost Γ + typeReadCost a + 5 * (typePrefix a).length + 8

theorem context_walk (Γ : List TypedSK.Ty) (input : List Bool) :
    ∃ time, time ≤ contextReadCost Γ ∧
      Walk (phaseEntry .header) (frame (packets (TypedSKCodec.contextTokens Γ) input) [] [])
        time (phaseEntry .header) (frame input (contextBits Γ) []) := by
  induction Γ generalizing input with
  | nil =>
    exact ⟨3, Nat.le_refl _, header_walk true true false input [] []⟩
  | cons a Γ ih =>
    simp only [TypedSKCodec.contextTokens, packet_append]
    let tail := TypedSKCodec.putToken .addAssumption input
    obtain ⟨firstTime, firstBound, first⟩ := ih (packets (TypedSKCodec.tyTokens a) tail)
    obtain ⟨typeTime, typeBound, typed⟩ := type_walk a tail (contextBits Γ) []
    rw [List.append_nil] at typed
    have head := header_walk true true true input (contextBits Γ) (typePrefix a)
    obtain ⟨lastTime, bindBound, bind⟩ := bind_walk a Γ input
    exact ⟨_, by simp only [contextReadCost]; omega, first.link (typed.link (head.link bind))⟩

private abbrev VariableControl := Fin 6 ⊕ (Fin 15 ⊕ (Fin 13 ⊕ Fin 4))
private def variableEncoding : StackProgram.Encoding VariableControl :=
  .sum (.fin 5) (.sum (.fin 14) (.sum (.fin 12) (.fin 3)))
private def variableRegisters : Fin 4 → Fin (Stacks + 1) := ![1, 2, 6, 7]
private def variableProgram : StackProgram.Program Stacks VariableControl :=
  StackProgram.seq (StackFrame.lift atomRegisters (readUnaryPayload false))
    (StackFrame.lift variableRegisters contextVariableProgram)
private def variableLabel (q : VariableControl) : Label := place .variable (variableEncoding.encode q)

private theorem variable_code_raw (q : Fin 38) :
    virtualProgram.code (place .variable q) =
      StackProgram.mapOp variableLabel (fun b => .goto (onPacketResult b))
        (variableProgram.code (variableEncoding.decode q)) := by
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem variable_code (q : VariableControl) :
    virtualProgram.code (variableLabel q) =
      StackProgram.mapOp variableLabel (fun b => .goto (onPacketResult b)) (variableProgram.code q) := by
  have operation := variable_code_raw (variableEncoding.encode q)
  rw [variableEncoding.decode_encode q] at operation
  exact operation

private theorem unary_phase (n : Nat) (input types : List Bool) (Γ : List TypedSK.Ty) :
    ∃ t, t ≤ 2 * n + 3 ∧ StackProgram.Exec (StackFrame.lift atomRegisters (readUnaryPayload false))
      (readUnaryPayload false).start (frame (List.replicate n true ++ false :: input) (contextBits Γ) types)
      t (true, frame input (contextBits Γ) (List.replicate n true ++ false :: types)) := by
  obtain ⟨time, bound, small⟩ := StackProgram.run_exists_exec _ _ _ _ _ (readUnary_variable n input types)
  let initial := frame (List.replicate n true ++ false :: input) (contextBits Γ) types
  have pull : StackFrame.pull atomRegisters initial =
      pairRegisters (List.replicate n true ++ false :: input) types := by
    funext i
    fin_cases i <;> rfl
  have injective : Function.Injective atomRegisters := by decide +kernel
  obtain ⟨result, trace, observe, retained⟩ :=
    StackFrame.exec_lift atomRegisters injective (readUnaryPayload false) small initial pull
  have same : result = frame input (contextBits Γ) (List.replicate n true ++ false :: types) := by
    funext i
    fin_cases i
    · exact congrFun observe 0
    · exact retained 1 (by intro j; fin_cases j <;> decide)
    · exact congrFun observe 1
    all_goals apply retained <;> intro j <;> fin_cases j <;> decide
  exact ⟨time, bound, same ▸ trace⟩

theorem variable_hit (before : List TypedSK.Ty) (ty : TypedSK.Ty)
    (after : List TypedSK.Ty) (input types : List Bool) :
    let Γ := before ++ ty :: after
    ∃ time, time ≤ 2 * before.length + 5 * (contextBits before).length +
        9 * (typePrefix ty).length + 13 ∧ Walk (phaseEntry .variable)
      (frame (List.replicate before.length true ++ false :: input) (contextBits Γ) types) time
      (phaseEntry .header) (frame input (contextBits Γ) (typePrefix ty ++ types)) := by
  let Γ := before ++ ty :: after
  let pre := frame input (contextBits Γ) (List.replicate before.length true ++ false :: types)
  obtain ⟨first, firstBound, parsed⟩ := unary_phase before.length input types Γ
  obtain ⟨second, secondBound, small⟩ := contextVariable_hit before ty after types
  have pull : StackFrame.pull variableRegisters pre =
      indexSlots (contextBits Γ) (List.replicate before.length true ++ false :: types) [] [] := by
    funext i
    fin_cases i <;> rfl
  have injective : Function.Injective variableRegisters := by decide +kernel
  obtain ⟨result, trace, observe, retained⟩ :=
    StackFrame.exec_lift variableRegisters injective contextVariableProgram small pre pull
  have exactFrame : result = frame input (contextBits Γ) (typePrefix ty ++ types) := by
    funext i
    fin_cases i
    · exact retained 0 (by intro j; fin_cases j <;> decide)
    · exact congrFun observe 0
    · exact congrFun observe 1
    · exact retained 3 (by intro j; fin_cases j <;> decide)
    · exact retained 4 (by intro j; fin_cases j <;> decide)
    · exact retained 5 (by intro j; fin_cases j <;> decide)
    · exact congrFun observe 2
    · exact congrFun observe 3
  rw [exactFrame] at trace
  have both := StackProgram.exec_seq _ _ parsed trace
  exact ⟨first + second, by omega, routed_walk variableProgram variableLabel onPacketResult variable_code both⟩

theorem variable_miss (Γ : List TypedSK.Ty) (extra : Nat) (input types : List Bool) :
    ∃ time r, time ≤ 2 * (Γ.length + extra) + 3 * (contextBits Γ).length + 6 ∧
      Walk (phaseEntry .variable)
      (frame (List.replicate (Γ.length + extra) true ++ false :: input) (contextBits Γ) types)
      time (phaseEntry .rejected) r := by
  let n := Γ.length + extra
  let pre := frame input (contextBits Γ) (List.replicate n true ++ false :: types)
  obtain ⟨first, firstBound, parsed⟩ := unary_phase n input types Γ
  obtain ⟨second, out, secondBound, small⟩ := contextVariable_miss Γ extra types
  have pull : StackFrame.pull variableRegisters pre =
      indexSlots (contextBits Γ) (List.replicate n true ++ false :: types) [] [] := by
    funext i
    fin_cases i <;> rfl
  have injective : Function.Injective variableRegisters := by decide +kernel
  obtain ⟨result, checked, _, _⟩ :=
    StackFrame.exec_lift variableRegisters injective contextVariableProgram small pre pull
  have both := StackProgram.exec_seq _ _ parsed checked
  exact ⟨first + second, result, by dsimp [n] at firstBound; omega,
    routed_walk variableProgram variableLabel onPacketResult variable_code both⟩

private abbrev ApplyControl := Fin 12 ⊕ (Fin 4 ⊕ Fin 13)
private def applyEncoding : StackProgram.Encoding ApplyControl :=
  .sum (.fin 11) (.sum (.fin 3) (.fin 12))
private def applyProgram : StackProgram.Program Stacks ApplyControl :=
  StackFrame.lift arrowRegisters typeStackApply
private def applyLabel (q : ApplyControl) : Label := place .app (applyEncoding.encode q)

private theorem apply_code_raw (q : Fin 29) :
    virtualProgram.code (place .app q) =
      StackProgram.mapOp applyLabel (fun b => .goto (onPacketResult b))
        (applyProgram.code (applyEncoding.decode q)) := by
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem apply_code (q : ApplyControl) :
    virtualProgram.code (applyLabel q) =
      StackProgram.mapOp applyLabel (fun b => .goto (onPacketResult b)) (applyProgram.code q) := by
  have operation := apply_code_raw (applyEncoding.encode q)
  rw [applyEncoding.decode_encode q] at operation
  exact operation

def applyCost (fn argument : TypedSK.Ty) : Nat :=
  prefixCost argument + 2 * (typePrefix argument).length + 9 +
    match fn with
    | .atom _ => 0
    | .arr a _ => prefixCost a

theorem application_walk (fn argument : TypedSK.Ty) (input context stack : List Bool) :
    let start := frame input context (typePrefix argument ++ (typePrefix fn ++ stack))
    let budget := applyCost fn argument
    match fn with
    | .atom _ => ∃ time out, time ≤ budget ∧ Walk (phaseEntry .app) start time (phaseEntry .rejected) out
    | .arr a b =>
      if a = argument then
        ∃ time, time ≤ budget ∧ Walk (phaseEntry .app) start time (phaseEntry .header)
          (frame input context (typePrefix b ++ stack))
      else ∃ time out, time ≤ budget ∧ Walk (phaseEntry .app) start time (phaseEntry .rejected) out := by
  let initial := frame input context (typePrefix argument ++ (typePrefix fn ++ stack))
  have injective : Function.Injective arrowRegisters := by decide +kernel
  have pull : StackFrame.pull arrowRegisters initial =
      arrowSlots (typePrefix argument ++ (typePrefix fn ++ stack)) [] [] [] := by
    funext i
    fin_cases i <;> rfl
  cases fn with
  | atom name =>
    obtain ⟨time, out, bound, small⟩ := typeStackApply_atom argument name stack
    obtain ⟨result, trace, _, _⟩ :=
      StackFrame.exec_lift arrowRegisters injective typeStackApply small initial pull
    exact ⟨time, result, by simp only [applyCost]; omega,
      routed_walk applyProgram applyLabel onPacketResult apply_code trace⟩
  | arr domain codomain =>
    obtain ⟨time, out, bound, small, resultEq⟩ := typeStackApply_arrow argument domain codomain stack
    obtain ⟨result, trace, observe, retained⟩ :=
      StackFrame.exec_lift arrowRegisters injective typeStackApply small initial pull
    change (if domain = argument then
      ∃ time, time ≤ applyCost (.arr domain codomain) argument ∧
        Walk (phaseEntry .app) initial time (phaseEntry .header)
          (frame input context (typePrefix codomain ++ stack))
      else ∃ time out, time ≤ applyCost (.arr domain codomain) argument ∧
        Walk (phaseEntry .app) initial time (phaseEntry .rejected) out)
    by_cases equal : domain = argument
    · rw [if_pos equal]
      have exactFrame : result = frame input context (typePrefix codomain ++ stack) := by
        have output := resultEq equal
        rw [output] at observe
        funext i
        fin_cases i
        · exact retained 0 (by intro j; fin_cases j <;> decide)
        · exact retained 1 (by intro j; fin_cases j <;> decide)
        · exact congrFun observe 0
        · exact congrFun observe 1
        · exact congrFun observe 2
        · exact retained 5 (by intro j; fin_cases j <;> decide)
        · exact congrFun observe 3
        · exact retained 7 (by intro j; fin_cases j <;> decide)
      simp only [decide_eq_true equal, exactFrame] at trace
      exact ⟨time, by simp only [applyCost]; omega,
        routed_walk applyProgram applyLabel onPacketResult apply_code trace⟩
    · rw [if_neg equal]
      simp only [decide_eq_false_iff_not.mpr equal] at trace
      exact ⟨time, result, by simp only [applyCost]; omega,
        routed_walk applyProgram applyLabel onPacketResult apply_code trace⟩

theorem asProgram_run (m : StackMachine.Machine) (fuel : Nat)
    (q : Fin (m.states + 1)) (r : StackMachine.Registers m.stacks) :
    StackProgram.run (asProgram m) fuel q r = StackMachine.run m fuel ⟨q, r⟩ := by
  induction fuel generalizing q r with
  | zero => rfl
  | succ fuel ih =>
    have operation : (asProgram m).code q = asOp (m.code q) := rfl
    cases code : m.code q <;>
      simp only [StackProgram.run, StackProgram.step, operation, StackMachine.run, code, asOp, ih]

end D5.S0.Rewriting.TypedSKCheckMachine
