/- GID: D5/S0/Rewriting/TypedSKCheckMachine
   generality: I
   mirror-B: none(waiver:finite-state-control)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed stack controller reads the annotated SK bit stream and emits the original result code. -/

import D5.S0.Rewriting.TypedSKSyntaxInput
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKCheckMachine

open Complexity
open D5.S0.Rewriting.TypedSKStackCompile

private abbrev Stacks := 7

private inductive Phase where
  | preflight | header | atom | arrow | variable | k | s | app | assumptions | result
  | rejected | malformed | splitEntry | split | route
  | saveA | saveB | saveC | mode | recipeK | recipeS | build
  | copyA | restoreA | copyB | restoreB | copyC | restoreC | clear

private def Phase.ordinal : Phase → Nat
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

private def asProgram (m : StackMachine.Machine) :
    StackProgram.Program m.stacks (Fin (m.states + 1)) :=
  ⟨m.start, fun q => asOp (m.code q)⟩

private theorem asOp_compileOp {k n : Nat} (op : StackProgram.Op k (Fin (n + 1))) :
    asOp (StackProgram.compileOp (.fin n) op) = op := by
  cases op <;> rfl

private theorem op_eq_of_compiled_eq {k n : Nat} {left right : StackProgram.Op k (Fin (n + 1))}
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

private def baseAddress (phase : Nat) : Nat :=
  ((blocks.take phase).map fun block => block.code.length).sum

private def entry (phase : Phase) : Nat :=
  baseAddress phase.ordinal + (blocks[phase.ordinal]?.map Block.start).getD 0

private def emitted : List (StackProgram.Op Stacks Nat) :=
  blocks.zipIdx.flatMap fun (block, index) =>
    block.code.map (StackProgram.mapOp (fun address => match address with
      | .current offset => baseAddress index + offset
      | .enter phase => entry phase) StackProgram.Op.halt)

-- Keep the label bound independent of the instruction list during elaboration.
private def states : Nat := 314

private theorem emitted_size : emitted.length = states + 1 := by
  decide +kernel

private theorem rejected_in_range : entry .rejected < states + 1 := by
  decide +kernel

private def stateIndex (q : Nat) : Fin (states + 1) :=
  if h : q < states + 1 then ⟨q, h⟩ else ⟨entry .rejected, rejected_in_range⟩

private def virtualProgram : StackProgram.Program Stacks (Fin (states + 1)) :=
  ⟨stateIndex (entry .preflight), fun q =>
    StackProgram.mapOp stateIndex StackProgram.Op.halt (emitted[q.val]?.getD (.halt false))⟩

-- The most frequently accessed scratch registers sit near the tape head.
-- Input and result remain in register zero.
private def physicalSlots : Fin (Stacks + 1) → Fin (Stacks + 1) :=
  ![0, 6, 3, 4, 5, 7, 2, 1]

private def program := StackFrame.lift physicalSlots virtualProgram

/-- This table uses the real grammar preflight, type stack operations,
context lookup and canonical output writer. The control graph is fixed
before the input is installed. -/
def checker : StackMachine.Machine := StackProgram.compile program (.fin states)

/-- Count the assembled stack instructions and the states of the
ordinary single-tape compilation. -/
theorem checker_ordinary_size :
    checker.states + 1 = 315 ∧ (StackCompile.compile checker).states + 1 = 18605 := by
  constructor
  · change states + 1 = 315
    exact emitted_size.symm.trans (by decide +kernel)
  · rw [targetStateCount]
    decide +kernel

private def place (phase : Phase) {n : Nat} (q : Fin n) : Fin (states + 1) :=
  stateIndex (baseAddress phase.ordinal + q.val)

private theorem routed_next {L : Type} (body : StackProgram.Program Stacks L)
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

private abbrev Label := Fin (states + 1)
private abbrev Registers := StackMachine.Registers Stacks

private inductive Walk : Label → Registers → Nat → Label → Registers → Prop where
  | same (q : Label) (r : Registers) : Walk q r 0 q r
  | next {q next done : Label} {r r' out : Registers} {ticks : Nat}
      (edge : StackProgram.step virtualProgram q r = .inr (next, r'))
      (rest : Walk next r' ticks done out) : Walk q r (ticks + 1) done out

private theorem Walk.link {a b c : Label} {r s t : Registers} {p q : Nat}
    (first : Walk a r p b s) (second : Walk b s q c t) :
    Walk a r (p + q) c t := by
  induction first with
  | same => simpa only [Nat.zero_add] using second
  | next edge _ ih =>
    simpa only [Nat.add_right_comm] using Walk.next edge (ih second)

private theorem Walk.finish {a b : Label} {r s : Registers} {p q : Nat}
    {result : Bool × Registers} (pre : Walk a r p b s)
    (rest : StackProgram.Exec virtualProgram b s q result) :
    StackProgram.Exec virtualProgram a r (p + q) result := by
  induction pre with
  | same => simpa only [Nat.zero_add] using rest
  | next edge _ ih =>
    simpa only [Nat.add_right_comm] using StackProgram.Exec.next edge (ih rest)

private theorem routed_walk {L : Type} (body : StackProgram.Program Stacks L)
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

private theorem Walk.register_length {q d : Label} {r out : Registers} {time : Nat}
    (h : Walk q r time d out) (j : Fin (Stacks + 1)) :
    (out j).length ≤ (r j).length + time := by
  induction h with
  | same => simp
  | @next q next done r r' out ticks edge _ ih =>
    have one : (r' j).length ≤ (r j).length + 1 := by
      cases instruction : virtualProgram.code q with
      | halt b => simp [StackProgram.step, instruction] at edge
      | goto destination =>
        simp only [StackProgram.step, instruction, Sum.inr.injEq, Prod.mk.injEq] at edge
        rw [← edge.2]
        omega
      | push slot bit destination =>
        simp only [StackProgram.step, instruction, Sum.inr.injEq, Prod.mk.injEq] at edge
        rw [← edge.2]
        by_cases eq : j = slot
        · subst j
          simp only [StackMachine.set_same, List.length_cons, Nat.le_refl]
        · simp only [StackMachine.set_other r eq]
          omega
      | pop slot empty zero one =>
        simp only [StackProgram.step, instruction, Sum.inr.injEq, Prod.mk.injEq] at edge
        rw [← edge.2]
        by_cases eq : j = slot
        · subst j
          simp only [StackMachine.set_same, List.length_tail]
          omega
        · simp only [StackMachine.set_other r eq]
          omega
      | peek slot empty zero one =>
        simp only [StackProgram.step, instruction, Sum.inr.injEq, Prod.mk.injEq] at edge
        rw [← edge.2]
        omega
    omega

private def phaseEntry (p : Phase) : Label := stateIndex (entry p)

private def onPacketResult (decision : Bool) : Label :=
  phaseEntry (if decision then .header else .rejected)

private def frame (input context types : List Bool) : Registers :=
  ![input, context, types, [], [], [], [], []]

private def headerTarget : Bool → Bool → Bool → Phase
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

private theorem header_walk (a b c : Bool) (input context types : List Bool) :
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

private theorem header_at_end (context types : List Bool) :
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

private def packets (tokens : List TypedSKCodec.Token) (tail : List Bool) : List Bool :=
  tokens.foldr TypedSKCodec.putToken tail

private theorem packet_append (left right : List TypedSKCodec.Token) (tail : List Bool) :
    packets (left ++ right) tail = packets left (packets right tail) := by
  simp [packets, List.foldr_append]

private theorem unary_atom_packet (name : Nat) (tail : List Bool) :
    TypedSKCodec.putToken (.atom name) tail =
      false :: false :: false :: (List.replicate name true ++ false :: tail) := by
  induction name with
  | zero => rfl
  | succ n ih =>
    have payload := congrArg (fun xs : List Bool => xs.drop 3) ih
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (fun xs : List Bool => false :: false :: false :: true :: xs) payload

private def typeReadCost : TypedSK.Ty → Nat
  | .atom n => 2 * n + 7
  | .arr a b => typeReadCost a + typeReadCost b + prefixCost a + prefixCost b +
      2 * ((typePrefix a).length + (typePrefix b).length) + 15

private theorem type_walk (ty : TypedSK.Ty) (input context types : List Bool) :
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

private def contextReadCost : List TypedSK.Ty → Nat
  | [] => 3
  | a :: Γ => contextReadCost Γ + typeReadCost a + 5 * (typePrefix a).length + 8

private theorem context_walk (Γ : List TypedSK.Ty) (input : List Bool) :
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

private theorem variable_hit (before : List TypedSK.Ty) (ty : TypedSK.Ty)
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

private theorem variable_miss (Γ : List TypedSK.Ty) (extra : Nat) (input types : List Bool) :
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

private def applyCost (fn argument : TypedSK.Ty) : Nat :=
  prefixCost argument + 2 * (typePrefix argument).length + 9 +
    match fn with
    | .atom _ => 0
    | .arr a _ => prefixCost a

private theorem application_walk (fn argument : TypedSK.Ty) (input context stack : List Bool) :
    let start := frame input context (typePrefix argument ++ (typePrefix fn ++ stack))
    match fn with
    | .atom name => ∃ time out, time ≤ applyCost fn argument ∧ Walk (phaseEntry .app) start time (phaseEntry .rejected) out
    | .arr a b =>
      if a = argument then
        ∃ time, time ≤ applyCost fn argument ∧ Walk (phaseEntry .app) start time (phaseEntry .header)
          (frame input context (typePrefix b ++ stack))
      else ∃ time out, time ≤ applyCost fn argument ∧ Walk (phaseEntry .app) start time (phaseEntry .rejected) out := by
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

private def annotateFrame (input context types a b c scratch pending : List Bool) : Registers :=
  ![input, context, types, a, b, c, scratch, pending]

private theorem annotateFrame_set_pending (input context types a b c scratch pending next : List Bool) :
    StackMachine.set (annotateFrame input context types a b c scratch pending) 7 next =
      annotateFrame input context types a b c scratch next := by
  funext i
  fin_cases i <;> rfl

private theorem annotate_pending_pop {start empty zero one : Label}
    (op : virtualProgram.code start = .pop 7 empty zero one)
    (input context types a b c scratch : List Bool) (bit : Bool) (tail : List Bool) :
    StackProgram.step virtualProgram start (annotateFrame input context types a b c scratch (bit :: tail)) =
      .inr (if bit then one else zero, annotateFrame input context types a b c scratch tail) := by
  rw [StackProgram.step, op]
  cases bit
  · change Sum.inr (zero,
      StackMachine.set (annotateFrame input context types a b c scratch (false :: tail)) 7 tail) = _
    simp [annotateFrame_set_pending]
  · change Sum.inr (one,
      StackMachine.set (annotateFrame input context types a b c scratch (true :: tail)) 7 tail) = _
    simp [annotateFrame_set_pending]

private def splitRegisters : Fin 3 → Fin (Stacks + 1) := ![2, 6, 7]
private def splitProgram : StackProgram.Program Stacks (Fin 12) :=
  StackFrame.lift splitRegisters delimitedTypeSegment
private def splitExit (decision : Bool) : Label :=
  phaseEntry (if decision then .route else .rejected)
private theorem split_code (q : Fin 12) :
    virtualProgram.code (place .split q) =
      StackProgram.mapOp (place .split) (fun b => .goto (splitExit b)) (splitProgram.code q) := by
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem split_entry_code :
    virtualProgram.code (phaseEntry .splitEntry) = .push 7 false (phaseEntry .split) := by
  apply op_eq_of_compiled_eq
  decide +kernel

private theorem split_program_start :
    place .split splitProgram.start = phaseEntry .split := by
  decide +kernel

private theorem split_registers_injective : Function.Injective splitRegisters := by
  decide +kernel

private def splitSpare : Fin 5 → Fin (Stacks + 1) := ![0, 1, 3, 4, 5]

private theorem split_spare_disjoint : ∀ i j, splitSpare i ≠ splitRegisters j := by
  decide +kernel

private theorem split_spare_slots :
    ∀ i, splitSpare i = 0 ∨ splitSpare i = 1 ∨ splitSpare i = 3 ∨
      splitSpare i = 4 ∨ splitSpare i = 5 := by
  decide +kernel

private theorem split_register_ext {out expected : Registers}
    (used : ∀ j, out (splitRegisters j) = expected (splitRegisters j))
    (spare : ∀ i, out (splitSpare i) = expected (splitSpare i)) :
    out = expected := by
  funext i
  fin_cases i
  · exact spare 0
  · exact spare 1
  · exact used 0
  · exact spare 2
  · exact spare 3
  · exact spare 4
  · exact used 1
  · exact used 2

private theorem split_frame_read (input context src a b c scratch pending : List Bool) :
    StackFrame.pull splitRegisters (annotateFrame input context src a b c scratch pending) =
      segmentSlots src scratch pending := by
  funext i
  fin_cases i <;> rfl

private theorem annotate_input (input context types a b c scratch pending : List Bool) :
    annotateFrame input context types a b c scratch pending 0 = input := by
  change input = input
  rfl

private theorem annotate_context (input context types a b c scratch pending : List Bool) :
    annotateFrame input context types a b c scratch pending 1 = context := by
  change context = context
  rfl

private theorem annotate_first (input context types a b c scratch pending : List Bool) :
    annotateFrame input context types a b c scratch pending 3 = a := by
  change a = a
  rfl

private theorem annotate_second (input context types a b c scratch pending : List Bool) :
    annotateFrame input context types a b c scratch pending 4 = b := by
  change b = b
  rfl

private theorem annotate_third (input context types a b c scratch pending : List Bool) :
    annotateFrame input context types a b c scratch pending 5 = c := by
  change c = c
  rfl

private theorem split_spare_agrees (before after : Registers)
    (atInput : before 0 = after 0) (atContext : before 1 = after 1)
    (atFirst : before 3 = after 3) (atSecond : before 4 = after 4)
    (atThird : before 5 = after 5) (i : Fin 5) :
    before (splitSpare i) = after (splitSpare i) := by
  rcases split_spare_slots i with slot | slot | slot | slot | slot
  · simpa only [slot] using atInput
  · simpa only [slot] using atContext
  · simpa only [slot] using atFirst
  · simpa only [slot] using atSecond
  · simpa only [slot] using atThird

private theorem split_frame_spare (input context src stack a b c scratch pending : List Bool)
    (i : Fin 5) :
    annotateFrame input context src a b c [] (false :: pending) (splitSpare i) =
      annotateFrame input context stack a b c scratch pending (splitSpare i) :=
  split_spare_agrees
    (annotateFrame input context src a b c [] (false :: pending))
    (annotateFrame input context stack a b c scratch pending)
    ((annotate_input input context src a b c [] (false :: pending)).trans
      (annotate_input input context stack a b c scratch pending).symm)
    ((annotate_context input context src a b c [] (false :: pending)).trans
      (annotate_context input context stack a b c scratch pending).symm)
    ((annotate_first input context src a b c [] (false :: pending)).trans
      (annotate_first input context stack a b c scratch pending).symm)
    ((annotate_second input context src a b c [] (false :: pending)).trans
      (annotate_second input context stack a b c scratch pending).symm)
    ((annotate_third input context src a b c [] (false :: pending)).trans
      (annotate_third input context stack a b c scratch pending).symm) i

private theorem split_frame_write (input context src stack a b c scratch pending : List Bool)
    (out : Registers)
    (observe : StackFrame.pull splitRegisters out = segmentSlots stack scratch pending)
    (retained : ∀ i, (∀ j, i ≠ splitRegisters j) →
      out i = annotateFrame input context src a b c [] (false :: pending) i) :
    out = annotateFrame input context stack a b c scratch pending := by
  apply split_register_ext
  · intro j
    exact congrFun (observe.trans (split_frame_read input context stack a b c scratch pending).symm) j
  · intro i
    exact (retained (splitSpare i) (split_spare_disjoint i)).trans
      (split_frame_spare input context src stack a b c scratch pending i)

private theorem split_segment_exec (ty : TypedSK.Ty)
    (input context stack a b c pending : List Bool) :
    ∃ time, time ≤ 2 + prefixCost ty + 1 ∧
      StackProgram.Exec splitProgram splitProgram.start
        (annotateFrame input context (typePrefix ty ++ stack) a b c [] (false :: pending)) time
        (true, annotateFrame input context stack a b c (typePrefix ty).reverse pending) := by
  let src := typePrefix ty ++ stack
  let armed := annotateFrame input context src a b c [] (false :: pending)
  have run := delimitedTypeSegment_run ty stack [] pending
  simp only [List.append_nil] at run
  obtain ⟨time, bound, small⟩ := StackProgram.run_exists_exec _ _ _ _ _ run
  obtain ⟨out, ran, observe, retained⟩ :=
    StackFrame.exec_lift splitRegisters split_registers_injective delimitedTypeSegment small armed
      (split_frame_read input context src a b c [] (false :: pending))
  have frame := split_frame_write input context src stack a b c (typePrefix ty).reverse pending
    out observe retained
  rw [frame] at ran
  exact ⟨time, bound, ran⟩

private theorem split_route_walk {r out : Registers} {time : Nat}
    (ran : StackProgram.Exec splitProgram splitProgram.start r time (true, out)) :
    Walk (phaseEntry .split) r time (phaseEntry .route) out := by
  have path : Walk (place .split splitProgram.start) r time (phaseEntry .route) out :=
    routed_walk splitProgram (place .split) splitExit split_code ran
  rw [split_program_start] at path
  exact path

private theorem split_walk (ty : TypedSK.Ty)
    (input context stack a b c pending : List Bool) :
    ∃ time, time ≤ prefixCost ty + 4 ∧ Walk (phaseEntry .splitEntry)
      (annotateFrame input context (typePrefix ty ++ stack) a b c [] pending) time
      (phaseEntry .route) (annotateFrame input context stack a b c (typePrefix ty).reverse pending) := by
  let initial := annotateFrame input context (typePrefix ty ++ stack) a b c [] pending
  let armed := annotateFrame input context (typePrefix ty ++ stack) a b c [] (false :: pending)
  have regs : StackMachine.set initial 7 (false :: pending) = armed :=
    annotateFrame_set_pending input context (typePrefix ty ++ stack) a b c [] pending (false :: pending)
  have push : StackProgram.step virtualProgram (phaseEntry .splitEntry) initial =
      .inr (phaseEntry .split, armed) := by
    rw [StackProgram.step, split_entry_code]
    change Sum.inr (phaseEntry .split, StackMachine.set initial 7 (false :: pending)) = _
    rw [regs]
  obtain ⟨time, budget, trace⟩ := split_segment_exec ty input context stack a b c pending
  exact ⟨time + 1, by omega, .next push (split_route_walk trace)⟩

private theorem direct_transfer (start low high done : Label) (src dst : Fin (Stacks + 1))
    (distinct : src ≠ dst)
    (read : virtualProgram.code start = .pop src done low high)
    (write0 : virtualProgram.code low = .push dst false start)
    (write1 : virtualProgram.code high = .push dst true start)
    (bits : List Bool) (r : Registers) (source : r src = bits) :
    Walk start r (2 * bits.length + 1) done
      (StackMachine.set (StackMachine.set r src []) dst (bits.reverse ++ r dst)) := by
  induction bits generalizing r with
  | nil =>
    have out : StackMachine.set (StackMachine.set r src []) dst (r dst) =
        StackMachine.set r src [] := by
      funext i
      by_cases h : i = dst
      · subst i
        simp [Ne.symm distinct]
      · simp [h]
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil,
      List.nil_append, out] using
      (Walk.next (q := start) (r := r)
        (by simp [StackProgram.step, read, source, StackMachine.branch])
        (Walk.same done (StackMachine.set r src [])))
  | cons bit rest ih =>
    let popped := StackMachine.set r src rest
    let pushed := StackMachine.set popped dst (bit :: r dst)
    let pushState := if bit then high else low
    have readBit : StackProgram.step virtualProgram start r = .inr (pushState, popped) := by
      cases bit <;> simp [StackProgram.step, read, source, StackMachine.branch, pushState, popped]
    have writeBit : StackProgram.step virtualProgram pushState popped = .inr (start, pushed) := by
      cases bit <;> simp [StackProgram.step, pushState, write0, write1, pushed, popped, Ne.symm distinct]
    have continued := ih pushed (by simp [pushed, popped, distinct])
    have same : StackMachine.set (StackMachine.set pushed src []) dst (rest.reverse ++ pushed dst) =
        StackMachine.set (StackMachine.set r src []) dst ((bit :: rest).reverse ++ r dst) := by
      exact StackWords.transfer_registers src dst distinct r bit rest
    rw [same] at continued
    have time : 2 * (bit :: rest).length + 1 = (2 * rest.length + 1) + 1 + 1 := by
      simp only [List.length_cons]
      omega
    rw [time]
    exact .next readBit (.next writeBit continued)

private def scriptCursor (p next : Phase) (bits : List Bool) (i : Nat) : Label :=
  if i < bits.length then stateIndex (baseAddress p.ordinal + i) else phaseEntry next

private theorem script_walk (p next : Phase) (bits : List Bool)
    (code : ∀ i : Fin bits.length, virtualProgram.code (scriptCursor p next bits i.val) =
      .push 7 (bits.reverse[i.val]'(by simpa only [List.length_reverse] using i.isLt))
        (scriptCursor p next bits (i.val + 1)))
    (start : scriptCursor p next bits 0 = phaseEntry p) (r : Registers) :
    Walk (phaseEntry p) r bits.length (phaseEntry next) (StackMachine.set r 7 (bits ++ r 7)) := by
  have replay (remaining : List Bool) (i : Nat) (suffix : bits.reverse.drop i = remaining)
      (r : Registers) :
      Walk (scriptCursor p next bits i) r remaining.length (phaseEntry next)
        (StackMachine.set r 7 (remaining.reverse ++ r 7)) := by
    induction remaining generalizing i r with
    | nil =>
      have ended : bits.length ≤ i := by
        simpa only [List.drop_eq_nil_iff, List.length_reverse] using suffix
      have identical : StackMachine.set r 7 (r 7) = r := by
        funext j
        by_cases hj : j = 7 <;> simp [StackMachine.set, hj]
      simpa only [scriptCursor, if_neg (Nat.not_lt.mpr ended), List.length_nil,
        List.reverse_nil, List.nil_append, identical] using Walk.same (phaseEntry next) r
    | cons bit rest ih =>
      have earlier : i < bits.length := by
        by_contra! ended
        have none : bits.reverse.drop i = [] := List.drop_eq_nil_iff.mpr
          (by simpa only [List.length_reverse] using ended)
        rw [none] at suffix
        contradiction
      have fields := List.cons.inj ((List.drop_eq_getElem_cons
        (l := bits.reverse) (by simpa only [List.length_reverse] using earlier)).symm.trans suffix)
      let pushed := StackMachine.set r 7 (bit :: r 7)
      have instruction : StackProgram.step virtualProgram (scriptCursor p next bits i) r =
          .inr (scriptCursor p next bits (i + 1), pushed) := by
        simp only [StackProgram.step, code ⟨i, earlier⟩, fields.1, pushed]
      have tail := ih (i + 1) fields.2 pushed
      have same : StackMachine.set pushed 7 (rest.reverse ++ pushed 7) =
          StackMachine.set r 7 ((bit :: rest).reverse ++ r 7) := by
        funext j
        by_cases hj : j = 7 <;> simp [pushed, StackMachine.set, hj, List.reverse_cons, List.append_assoc]
      rw [same] at tail
      exact Walk.next instruction tail
  have path := replay bits.reverse 0 List.drop_zero r
  simpa only [start, List.length_reverse, List.reverse_reverse] using path

private def kRoute : List Bool := [false, true, false, false]
private def sRoute : List Bool := [true, false, false, true, false, false]

private theorem load_k (r : Registers) :
    Walk (phaseEntry .k) r 4 (phaseEntry .splitEntry)
      (StackMachine.set r 7 (kRoute ++ r 7)) :=
  script_walk .k .splitEntry kRoute
    (by intro i; change Fin 4 at i; fin_cases i <;> apply op_eq_of_compiled_eq <;> decide +kernel)
    rfl r

private theorem load_s (r : Registers) :
    Walk (phaseEntry .s) r 6 (phaseEntry .splitEntry)
      (StackMachine.set r 7 (sRoute ++ r 7)) :=
  script_walk .s .splitEntry sRoute
    (by intro i; change Fin 6 at i; fin_cases i <;> apply op_eq_of_compiled_eq <;> decide +kernel)
    rfl r

private def annotationTarget : Bool → Bool → Phase
  | false, false => .saveA
  | false, true => .saveB
  | true, false => .saveC
  | true, true => .rejected

private def annotationBranch (flag : Bool) : Fin 3 := if flag then 2 else 1

private theorem route_code_first :
    virtualProgram.code (phaseEntry .route) = .pop 7 (phaseEntry .rejected)
      (place .route (annotationBranch false)) (place .route (annotationBranch true)) := by
  apply op_eq_of_compiled_eq
  decide +kernel

private theorem route_code_second (flag : Bool) :
    virtualProgram.code (place .route (annotationBranch flag)) =
      .pop 7 (phaseEntry .rejected) (phaseEntry (annotationTarget flag false))
        (phaseEntry (annotationTarget flag true)) := by
  cases flag <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem route_annotation (first second : Bool) (input context types a b c scratch tail : List Bool) :
    Walk (phaseEntry .route) (annotateFrame input context types a b c scratch (first :: second :: tail)) 2
      (phaseEntry (annotationTarget first second)) (annotateFrame input context types a b c scratch tail) := by
  let r0 := annotateFrame input context types a b c scratch (first :: second :: tail)
  let r1 := annotateFrame input context types a b c scratch (second :: tail)
  let r2 := annotateFrame input context types a b c scratch tail
  have pop1 : StackProgram.step virtualProgram (phaseEntry .route) r0 =
        .inr (place .route (annotationBranch first), r1) := by
    have edge := annotate_pending_pop route_code_first input context types a b c scratch
      first (second :: tail)
    cases first <;> exact edge
  have pop2 : StackProgram.step virtualProgram (place .route (annotationBranch first)) r1 =
        .inr (phaseEntry (annotationTarget first second), r2) := by
    have edge := annotate_pending_pop (route_code_second first) input context types a b c scratch
      second tail
    cases second <;> exact edge
  exact .next pop1 (.next pop2 (.same _ _))

private inductive Annotation where
  | first | second | third

private def Annotation.target : Annotation → Phase
  | .first => .saveA
  | .second => .saveB
  | .third => .saveC

private def Annotation.index : Annotation → Fin (Stacks + 1)
  | .first => 3
  | .second => 4
  | .third => 5

private def Annotation.after : Annotation → Phase
  | .first => .mode
  | .second => .splitEntry
  | .third => .splitEntry

private def Annotation.tag : Annotation → Bool × Bool
  | .first => (false, false)
  | .second => (false, true)
  | .third => (true, false)

private theorem save_annotation (column : Annotation) (bits : List Bool) (r : Registers)
    (source : r 6 = bits.reverse) :
    Walk (phaseEntry column.target) r (2 * bits.length + 1) (phaseEntry column.after)
      (StackMachine.set (StackMachine.set r 6 []) column.index (bits ++ r column.index)) := by
  have stored := direct_transfer (phaseEntry column.target) (place column.target (1 : Fin 3))
    (place column.target (2 : Fin 3)) (phaseEntry column.after) 6 column.index
    (by cases column <;> decide)
    (by cases column <;> apply op_eq_of_compiled_eq <;> decide +kernel)
    (by cases column <;> apply op_eq_of_compiled_eq <;> decide +kernel)
    (by cases column <;> apply op_eq_of_compiled_eq <;> decide +kernel) bits.reverse r source
  simpa only [List.length_reverse, List.reverse_reverse] using stored

private def RecipeCommand := Option Annotation

private def recipeBits : List RecipeCommand → List Bool
  | [] => []
  | some .first :: rest => false :: false :: recipeBits rest
  | some .second :: rest => false :: true :: recipeBits rest
  | some .third :: rest => true :: false :: recipeBits rest
  | none :: rest => true :: true :: recipeBits rest

private def kRecipe : List RecipeCommand :=
  [.some .first, .some .second, none, .some .first, none]

private def sRecipe : List RecipeCommand :=
  [.some .third, .some .first, none, .some .second, .some .first, none, none,
    .some .third, .some .second, none, .some .first, none, none]

private def applyRecipe (a b c : List Bool) : List RecipeCommand → List Bool → List Bool
  | [], types => types
  | some .first :: rest, types => applyRecipe a b c rest (a ++ types)
  | some .second :: rest, types => applyRecipe a b c rest (b ++ types)
  | some .third :: rest, types => applyRecipe a b c rest (c ++ types)
  | none :: rest, types => applyRecipe a b c rest (true :: types)

private def Annotation.copy : Annotation → Phase
  | .first => .copyA
  | .second => .copyB
  | .third => .copyC

private def Annotation.restore : Annotation → Phase
  | .first => .restoreA
  | .second => .restoreB
  | .third => .restoreC

private theorem restore_code (column : Annotation) (q : Fin 5) :
    virtualProgram.code (place column.restore q) =
      let ops : Vector (StackProgram.Op Stacks Label) 5 := #v[
        .pop 6 (phaseEntry .build) (place column.restore (1 : Fin 5))
          (place column.restore (3 : Fin 5)),
        .push column.index false (place column.restore (2 : Fin 5)),
        .push 2 false (place column.restore (0 : Fin 5)),
        .push column.index true (place column.restore (4 : Fin 5)),
        .push 2 true (place column.restore (0 : Fin 5))]
      ops[q] := by
  cases column <;> fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem restore_copy (column : Annotation) (remaining : List Bool) (r : Registers)
    (source : r 6 = remaining) :
    Walk (phaseEntry column.restore) r (3 * remaining.length + 1) (phaseEntry .build)
      (StackMachine.set (StackMachine.set (StackMachine.set r 6 []) column.index
        (remaining.reverse ++ r column.index)) 2 (remaining.reverse ++ r 2)) := by
  have distinct : column.index ≠ 2 := by cases column <;> decide
  have notWork : 6 ≠ column.index := by cases column <;> decide
  let start := phaseEntry column.restore
  let slot := fun q : Fin 5 => place column.restore q
  have origin : start = slot 0 := by cases column <;> rfl
  induction remaining generalizing r with
  | nil =>
    have transfer : StackProgram.step virtualProgram start r =
        .inr (phaseEntry .build, StackMachine.set r 6 []) := by
      simp [origin, slot, restore_code, StackProgram.step, source, StackMachine.branch]
    have reset : StackMachine.set (StackMachine.set (StackMachine.set r 6 []) column.index
        (r column.index)) 2 (r 2) = StackMachine.set r 6 [] := by
      funext j
      by_cases h : j = column.index
      · subst j
        simp [Ne.symm notWork, distinct]
      · by_cases hh : j = 2
        · subst j
          simp [Ne.symm distinct]
        · simp [h, hh]
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil,
      List.nil_append, reset] using Walk.next transfer (Walk.same _ _)
  | cons bit tail ih =>
    let one := StackMachine.set r 6 tail
    let two := StackMachine.set one column.index (bit :: r column.index)
    let three := StackMachine.set two 2 (bit :: r 2)
    have read : StackProgram.step virtualProgram start r =
        .inr (if bit then slot 3 else slot 1, one) := by
      cases bit <;> simp [origin, slot, restore_code, StackProgram.step, source, StackMachine.branch, one]
    have copy : StackProgram.step virtualProgram (if bit then slot 3 else slot 1) one =
        .inr (if bit then slot 4 else slot 2, two) := by
      cases bit <;> simp [slot, restore_code, StackProgram.step, one, two, Ne.symm notWork]
    have push : StackProgram.step virtualProgram (if bit then slot 4 else slot 2) two =
        .inr (start, three) := by
      cases bit <;> simp [origin, slot, restore_code, StackProgram.step, one, two, three, Ne.symm distinct]
    have more := ih three (by simp [one, two, three, notWork])
    have same : StackMachine.set (StackMachine.set (StackMachine.set three 6 []) column.index
        (tail.reverse ++ three column.index)) 2 (tail.reverse ++ three 2) =
        StackMachine.set (StackMachine.set (StackMachine.set r 6 []) column.index
          ((bit :: tail).reverse ++ r column.index)) 2 ((bit :: tail).reverse ++ r 2) := by
      have semantics := StackWords.scatter_registers 6 column.index 2 notWork (by decide)
        distinct false true r bit tail
      simpa [one, two, three, StackWords.map_identity] using semantics
    rw [same] at more
    have time : 3 * (bit :: tail).length + 1 = (3 * tail.length + 1) + 1 + 1 + 1 := by
      simp only [List.length_cons]
      omega
    rw [time]
    exact .next read (.next copy (.next push more))

private theorem copy_annotation (column : Annotation) (r : Registers) (empty : r 6 = []) :
    Walk (phaseEntry column.copy) r (5 * (r column.index).length + 2) (phaseEntry .build)
      (StackMachine.set r 2 (r column.index ++ r 2)) := by
  let mid := StackMachine.set (StackMachine.set r column.index []) 6 (r column.index).reverse
  have move : Walk (phaseEntry column.copy) r (2 * (r column.index).length + 1)
      (phaseEntry column.restore) mid := by
    have actual := direct_transfer (phaseEntry column.copy) (place column.copy (1 : Fin 3))
      (place column.copy (2 : Fin 3)) (phaseEntry column.restore) column.index 6
      (by cases column <;> decide)
      (by cases column <;> apply op_eq_of_compiled_eq <;> decide +kernel)
      (by cases column <;> apply op_eq_of_compiled_eq <;> decide +kernel)
      (by cases column <;> apply op_eq_of_compiled_eq <;> decide +kernel) (r column.index) r rfl
    simpa only [empty, List.append_nil, mid] using actual
  have read : mid 6 = (r column.index).reverse := by simp [mid]
  have restored := restore_copy column (r column.index).reverse mid read
  have exactResult :
      StackMachine.set (StackMachine.set (StackMachine.set mid 6 []) column.index
        ((r column.index).reverse.reverse ++ mid column.index)) 2
        ((r column.index).reverse.reverse ++ mid 2) =
      StackMachine.set r 2 (r column.index ++ r 2) := by
    have notWork : column.index ≠ 6 := by cases column <;> decide
    have notType : (2 : Fin (Stacks + 1)) ≠ column.index := by cases column <;> decide
    have typeNotWork : (2 : Fin (Stacks + 1)) ≠ 6 := by decide
    have midIndex : mid column.index = [] := by
      simp only [mid, StackMachine.set_other _ notWork, StackMachine.set_same]
    have midType : mid 2 = r 2 := by
      simp only [mid, StackMachine.set_other _ typeNotWork, StackMachine.set_other _ notType]
    simp only [List.reverse_reverse, midIndex, midType, List.append_nil]
    funext j
    by_cases atType : j = 2
    · subst j
      simp only [StackMachine.set_same]
    · simp only [StackMachine.set_other _ atType]
      by_cases atIndex : j = column.index
      · rw [atIndex, StackMachine.set_same]
      · rw [StackMachine.set_other _ atIndex]
        by_cases atWork : j = 6
        · rw [atWork, StackMachine.set_same, empty]
        · simp only [mid, StackMachine.set_other _ atWork, StackMachine.set_other _ atIndex]
  rw [exactResult] at restored
  have cost := move.link restored
  simp only [List.length_reverse] at cost
  convert cost using 1 <;> omega

private theorem clear_annotation_frame (input context types a b c : List Bool) :
    Walk (phaseEntry .clear) (annotateFrame input context types a b c [] [])
      (a.length + b.length + c.length + 3) (phaseEntry .header) (frame input context types) := by
  let r := annotateFrame input context types a b c [] []
  let afterA := annotateFrame input context types [] b c [] []
  let afterB := annotateFrame input context types [] [] c [] []
  have clearSlot (start next : Label) (slot : Fin (Stacks + 1))
      (atCode : virtualProgram.code start = .pop slot next start start)
      (bits : List Bool) (regs : Registers) (entryBits : regs slot = bits) :
      Walk start regs (bits.length + 1) next (StackMachine.set regs slot []) := by
    induction bits generalizing regs with
    | nil =>
      exact .next (by simp [StackProgram.step, atCode, entryBits, StackMachine.branch]) (.same _ _)
    | cons bit rest ih =>
      let popped := StackMachine.set regs slot rest
      have edge : StackProgram.step virtualProgram start regs = .inr (start, popped) := by
        cases bit <;> simp [StackProgram.step, atCode, entryBits, StackMachine.branch, popped]
      have cont := ih popped (by simp [popped])
      have state : StackMachine.set popped slot [] = StackMachine.set regs slot [] := by
        funext j
        by_cases hj : j = slot <;> simp [popped, StackMachine.set, hj]
      rw [state] at cont
      exact .next edge cont
  have first := clearSlot (phaseEntry .clear) (place .clear (1 : Fin 3)) 3
    (op_eq_of_compiled_eq (by decide +kernel)) a r rfl
  have second := clearSlot (place .clear (1 : Fin 3)) (place .clear (2 : Fin 3)) 4
    (op_eq_of_compiled_eq (by decide +kernel)) b afterA rfl
  have third := clearSlot (place .clear (2 : Fin 3)) (phaseEntry .header) 5
    (op_eq_of_compiled_eq (by decide +kernel)) c afterB rfl
  have aEq : StackMachine.set r 3 [] = afterA := by funext i; fin_cases i <;> rfl
  have bEq : StackMachine.set afterA 4 [] = afterB := by funext i; fin_cases i <;> rfl
  have cEq : StackMachine.set afterB 5 [] = frame input context types := by funext i; fin_cases i <;> rfl
  rw [aEq] at first
  rw [bEq] at second
  rw [cEq] at third
  convert first.link (second.link third) using 1 <;> omega

private def recipeTarget : RecipeCommand → Label
  | some column => phaseEntry column.copy
  | none => place .build (3 : Fin 4)

private theorem recipe_code_first :
    virtualProgram.code (phaseEntry .build) =
      .pop 7 (phaseEntry .clear) (place .build (1 : Fin 4)) (place .build (2 : Fin 4)) := by
  apply op_eq_of_compiled_eq
  decide +kernel

private theorem recipe_code_second (bit : Bool) :
    virtualProgram.code (if bit then place .build (2 : Fin 4) else place .build (1 : Fin 4)) =
      .pop 7 (phaseEntry .rejected)
        (if bit then phaseEntry .copyC else phaseEntry .copyA)
        (if bit then place .build (3 : Fin 4) else phaseEntry .copyB) := by
  cases bit <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem recipe_code_arrow :
    virtualProgram.code (place .build (3 : Fin 4)) = .push 2 true (phaseEntry .build) := by
  apply op_eq_of_compiled_eq
  decide +kernel

private theorem recipe_route (command : RecipeCommand) (tail : List RecipeCommand)
    (input context types a b c : List Bool) :
    Walk (phaseEntry .build)
      (annotateFrame input context types a b c [] (recipeBits (command :: tail)))
      2 (recipeTarget command) (annotateFrame input context types a b c [] (recipeBits tail)) := by
  have route (x y : Bool) (tail : List Bool) :
      Walk (phaseEntry .build) (annotateFrame input context types a b c [] (x :: y :: tail)) 2
        (if x then (if y then place .build (3 : Fin 4) else phaseEntry .copyC)
          else if y then phaseEntry .copyB else phaseEntry .copyA)
        (annotateFrame input context types a b c [] tail) := by
    let r1 := annotateFrame input context types a b c [] (y :: tail)
    let r2 := annotateFrame input context types a b c [] tail
    let middle := if x then place .build (2 : Fin 4) else place .build (1 : Fin 4)
    have step1 : StackProgram.step virtualProgram (phaseEntry .build)
        (annotateFrame input context types a b c [] (x :: y :: tail)) = .inr (middle, r1) := by
      exact annotate_pending_pop recipe_code_first input context types a b c [] x (y :: tail)
    have step2 : StackProgram.step virtualProgram middle r1 =
        .inr ((if x then (if y then place .build (3 : Fin 4) else phaseEntry .copyC)
          else if y then phaseEntry .copyB else phaseEntry .copyA), r2) := by
      have edge := annotate_pending_pop (recipe_code_second x) input context types a b c [] y tail
      cases x <;> cases y <;> exact edge
    exact .next step1 (.next step2 (.same _ _))
  cases command with
  | none => exact route true true (recipeBits tail)
  | some column =>
    cases column
    · exact route false false (recipeBits tail)
    · exact route false true (recipeBits tail)
    · exact route true false (recipeBits tail)

private def recipeCost (a b c : List Bool) : List RecipeCommand → Nat
  | [] => a.length + b.length + c.length + 4
  | none :: rest => 3 + recipeCost a b c rest
  | some .first :: rest => 5 * a.length + 4 + recipeCost a b c rest
  | some .second :: rest => 5 * b.length + 4 + recipeCost a b c rest
  | some .third :: rest => 5 * c.length + 4 + recipeCost a b c rest

private theorem recipe_walk (commands : List RecipeCommand) (input context types a b c : List Bool) :
    Walk (phaseEntry .build)
      (annotateFrame input context types a b c [] (recipeBits commands))
      (recipeCost a b c commands) (phaseEntry .header) (frame input context (applyRecipe a b c commands types)) := by
  induction commands generalizing types with
  | nil =>
    let r := annotateFrame input context types a b c [] []
    have empty : StackMachine.set r 7 [] = r := by funext i; fin_cases i <;> rfl
    have enter : StackProgram.step virtualProgram (phaseEntry .build) r =
        .inr (phaseEntry .clear, r) := by
      rw [StackProgram.step, recipe_code_first]
      change Sum.inr (phaseEntry .clear, StackMachine.set r 7 []) = _
      rw [empty]
    have clean := clear_annotation_frame input context types a b c
    exact .next enter clean
  | cons command rest ih =>
    have route := recipe_route command rest input context types a b c
    cases command with
    | none =>
      let r := annotateFrame input context types a b c [] (recipeBits rest)
      let after := annotateFrame input context (true :: types) a b c [] (recipeBits rest)
      have arrow : StackProgram.step virtualProgram (recipeTarget none) r =
          .inr (phaseEntry .build, after) := by
        have regs : StackMachine.set r 2 (true :: types) = after := by
          funext i
          fin_cases i <;> rfl
        change StackProgram.step virtualProgram (place .build (3 : Fin 4)) r = _
        rw [StackProgram.step, recipe_code_arrow]
        change Sum.inr (phaseEntry .build, StackMachine.set r 2 (true :: types)) = _
        rw [regs]
      have more := ih (true :: types)
      have path := route.link (Walk.next arrow more)
      have ticks : recipeCost a b c (none :: rest) = 2 + (recipeCost a b c rest + 1) := by
        simp only [recipeCost]
        omega
      rw [ticks]
      exact path
    | some column =>
      let r := annotateFrame input context types a b c [] (recipeBits rest)
      have copy := copy_annotation column r rfl
      have same : StackMachine.set r 2 (r column.index ++ r 2) =
          annotateFrame input context (r column.index ++ types) a b c [] (recipeBits rest) := by
        funext i
        fin_cases i <;> rfl
      rw [same] at copy
      have more := ih (r column.index ++ types)
      have observe := route.link (copy.link more)
      have cost : recipeCost a b c (some column :: rest) =
          5 * (r column.index).length + 4 + recipeCost a b c rest := by
        cases column <;> rfl
      have ticks : 5 * (r column.index).length + 4 + recipeCost a b c rest =
          2 + ((5 * (r column.index).length + 2) + recipeCost a b c rest) := by omega
      rw [cost, ticks]
      cases column <;> exact observe

private def saveCost (ty : TypedSK.Ty) : Nat :=
  prefixCost ty + 2 * (typePrefix ty).length + 7

private theorem annotate_split_save (column : Annotation) (ty : TypedSK.Ty)
    (input context stack a b c tail : List Bool) :
    let tag := column.tag
    let prior := annotateFrame input context (typePrefix ty ++ stack) a b c []
      (tag.1 :: tag.2 :: tail)
    let resolved := annotateFrame input context stack a b c [] tail
    ∃ time, time ≤ saveCost ty ∧ Walk (phaseEntry .splitEntry) prior time (phaseEntry column.after)
      (StackMachine.set resolved column.index (typePrefix ty ++ resolved column.index)) := by
  cases column <;> dsimp only
  · obtain ⟨time, bound, found⟩ := split_walk ty input context stack a b c (false :: false :: tail)
    have routed := route_annotation false false input context stack a b c (typePrefix ty).reverse tail
    let r := annotateFrame input context stack a b c (typePrefix ty).reverse tail
    have saved := save_annotation .first (typePrefix ty) r rfl
    have actual : StackMachine.set (StackMachine.set r 6 []) 3 (typePrefix ty ++ r 3) =
        StackMachine.set (annotateFrame input context stack a b c [] tail) 3
          (typePrefix ty ++ a) := by funext i; fin_cases i <;> rfl
    simp only [Annotation.index] at saved
    rw [actual] at saved
    exact ⟨_, by simp only [saveCost]; omega, found.link (routed.link saved)⟩
  · obtain ⟨time, bound, found⟩ := split_walk ty input context stack a b c (false :: true :: tail)
    have routed := route_annotation false true input context stack a b c (typePrefix ty).reverse tail
    let r := annotateFrame input context stack a b c (typePrefix ty).reverse tail
    have saved := save_annotation .second (typePrefix ty) r rfl
    have actual : StackMachine.set (StackMachine.set r 6 []) 4 (typePrefix ty ++ r 4) =
        StackMachine.set (annotateFrame input context stack a b c [] tail) 4
          (typePrefix ty ++ b) := by funext i; fin_cases i <;> rfl
    simp only [Annotation.index] at saved
    rw [actual] at saved
    exact ⟨_, by simp only [saveCost]; omega, found.link (routed.link saved)⟩
  · obtain ⟨time, bound, found⟩ := split_walk ty input context stack a b c (true :: false :: tail)
    have routed := route_annotation true false input context stack a b c (typePrefix ty).reverse tail
    let r := annotateFrame input context stack a b c (typePrefix ty).reverse tail
    have saved := save_annotation .third (typePrefix ty) r rfl
    have actual : StackMachine.set (StackMachine.set r 6 []) 5 (typePrefix ty ++ r 5) =
        StackMachine.set (annotateFrame input context stack a b c [] tail) 5
          (typePrefix ty ++ c) := by funext i; fin_cases i <;> rfl
    simp only [Annotation.index] at saved
    rw [actual] at saved
    exact ⟨_, by simp only [saveCost]; omega, found.link (routed.link saved)⟩

private theorem mode_code :
    virtualProgram.code (phaseEntry .mode) =
      .peek 5 (phaseEntry .recipeK) (phaseEntry .recipeS) (phaseEntry .recipeS) := by
  apply op_eq_of_compiled_eq
  decide +kernel

private theorem mode_walk (c : List Bool) (input context types a b : List Bool) :
    Walk (phaseEntry .mode) (annotateFrame input context types a b c [] []) 1
      (phaseEntry (if c.isEmpty then .recipeK else .recipeS))
      (annotateFrame input context types a b c [] []) := by
  apply Walk.next _ (.same _ _)
  rw [StackProgram.step, mode_code]
  cases c with
  | nil => rfl
  | cons bit c => cases bit <;> rfl

private def kCost (a b : TypedSK.Ty) : Nat :=
  15 + saveCost a + saveCost b + recipeCost (typePrefix a) (typePrefix b) [] kRecipe

private theorem k_walk (a b : TypedSK.Ty) (input context types : List Bool) :
    ∃ steps, steps ≤ kCost a b ∧ Walk (phaseEntry .k)
      (frame input context (typePrefix b ++ (typePrefix a ++ types))) steps
      (phaseEntry .header) (frame input context (typePrefix (.arr a (.arr b a)) ++ types)) := by
  let x := typePrefix a
  let y := typePrefix b
  let raw := frame input context (y ++ (x ++ types))
  have initial := load_k raw
  have regs : StackMachine.set raw 7 (kRoute ++ raw 7) =
      annotateFrame input context (y ++ (x ++ types)) [] [] [] [] kRoute := by
    funext i
    fin_cases i <;> rfl
  rw [regs] at initial
  obtain ⟨first, firstBound, saveB⟩ := annotate_split_save .second b input context (x ++ types) [] [] [] [false, false]
  have finishB : StackMachine.set (annotateFrame input context (x ++ types) [] [] [] [] [false, false])
      4 (y ++ []) = annotateFrame input context (x ++ types) [] y [] [] [false, false] := by
    rw [List.append_nil]
    funext i
    fin_cases i <;> rfl
  simp only [Annotation.index] at saveB
  change Walk _ _ _ _
    (StackMachine.set (annotateFrame input context (x ++ types) [] [] [] [] [false, false])
      4 (y ++ [])) at saveB
  rw [finishB] at saveB
  obtain ⟨second, secondBound, saveA⟩ := annotate_split_save .first a input context types [] y [] []
  have finishA : StackMachine.set (annotateFrame input context types [] y [] [] []) 3 (x ++ []) =
      annotateFrame input context types x y [] [] [] := by
    rw [List.append_nil]
    funext i
    fin_cases i <;> rfl
  simp only [Annotation.index] at saveA
  change Walk _ _ _ _
    (StackMachine.set (annotateFrame input context types [] y [] [] []) 3 (x ++ [])) at saveA
  rw [finishA] at saveA
  let after := annotateFrame input context types x y [] [] []
  have recipe := script_walk .recipeK .build (recipeBits kRecipe)
    (by intro i; change Fin 10 at i; fin_cases i <;> apply op_eq_of_compiled_eq <;> decide +kernel)
    rfl after
  have recipeFrame : StackMachine.set after 7 (recipeBits kRecipe ++ after 7) =
      annotateFrame input context types x y [] [] (recipeBits kRecipe) := by
    change StackMachine.set after 7 (recipeBits kRecipe ++ []) = _
    rw [List.append_nil]
    funext i
    fin_cases i <;> rfl
  rw [recipeFrame] at recipe
  have built := recipe_walk kRecipe input context types x y []
  have composed := initial.link (saveB.link (saveA.link
    ((mode_walk [] input context types x y).link (recipe.link built))))
  let ticks := 4 + (first + (second + (1 + ((recipeBits kRecipe).length + recipeCost x y [] kRecipe))))
  refine ⟨ticks, ?_, ?_⟩
  · simp only [ticks, kCost, x, y, recipeBits, kRecipe, List.length_cons, List.length_nil]
    omega
  · have word : applyRecipe x y [] kRecipe types = typePrefix (.arr a (.arr b a)) ++ types := by
      simp [applyRecipe, kRecipe, typePrefix, x, y, List.append_assoc]
    change Walk (phaseEntry .k) raw ticks (phaseEntry .header)
      (frame input context (applyRecipe x y [] kRecipe types)) at composed
    rw [word] at composed
    exact composed

private def sCost (a b c : TypedSK.Ty) : Nat :=
  33 + saveCost a + saveCost b + saveCost c +
    recipeCost (typePrefix a) (typePrefix b) (typePrefix c) sRecipe

private theorem s_walk (a b c : TypedSK.Ty) (input context types : List Bool) :
    ∃ steps, steps ≤ sCost a b c ∧ Walk (phaseEntry .s)
      (frame input context (typePrefix c ++ (typePrefix b ++ (typePrefix a ++ types)))) steps
      (phaseEntry .header)
        (frame input context (typePrefix (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) ++ types)) := by
  let x := typePrefix a
  let y := typePrefix b
  let z := typePrefix c
  let raw := frame input context (z ++ (y ++ (x ++ types)))
  have initial := load_s raw
  have regs : StackMachine.set raw 7 (sRoute ++ raw 7) =
      annotateFrame input context (z ++ (y ++ (x ++ types))) [] [] [] [] sRoute := by
    funext i
    fin_cases i <;> rfl
  rw [regs] at initial
  obtain ⟨first, firstBound, saveC⟩ := annotate_split_save .third c input context (y ++ (x ++ types)) [] [] []
    [false, true, false, false]
  obtain ⟨second, secondBound, saveB⟩ := annotate_split_save .second b input context (x ++ types) [] [] z [false, false]
  obtain ⟨third, thirdBound, saveA⟩ := annotate_split_save .first a input context types [] y z []
  have finishC : StackMachine.set
      (annotateFrame input context (y ++ (x ++ types)) [] [] [] [] [false, true, false, false])
      5 (z ++ []) =
      annotateFrame input context (y ++ (x ++ types)) [] [] z [] [false, true, false, false] := by
    rw [List.append_nil]
    funext i
    fin_cases i <;> rfl
  have finishB : StackMachine.set (annotateFrame input context (x ++ types) [] [] z [] [false, false])
      4 (y ++ []) = annotateFrame input context (x ++ types) [] y z [] [false, false] := by
    rw [List.append_nil]
    funext i
    fin_cases i <;> rfl
  have finishA : StackMachine.set (annotateFrame input context types [] y z [] []) 3 (x ++ []) =
      annotateFrame input context types x y z [] [] := by
    rw [List.append_nil]
    funext i
    fin_cases i <;> rfl
  simp only [Annotation.index] at saveC saveB saveA
  change Walk _ _ _ _
    (StackMachine.set (annotateFrame input context (y ++ (x ++ types)) [] [] [] []
      [false, true, false, false]) 5 (z ++ [])) at saveC
  change Walk _ _ _ _
    (StackMachine.set (annotateFrame input context (x ++ types) [] [] z [] [false, false])
      4 (y ++ [])) at saveB
  change Walk _ _ _ _
    (StackMachine.set (annotateFrame input context types [] y z [] []) 3 (x ++ [])) at saveA
  rw [finishC] at saveC
  rw [finishB] at saveB
  rw [finishA] at saveA
  let after := annotateFrame input context types x y z [] []
  have recipe := script_walk .recipeS .build (recipeBits sRecipe)
    (by intro i; change Fin 26 at i; fin_cases i <;> apply op_eq_of_compiled_eq <;> decide +kernel)
    rfl after
  have recipeFrame : StackMachine.set after 7 (recipeBits sRecipe ++ after 7) =
      annotateFrame input context types x y z [] (recipeBits sRecipe) := by
    change StackMachine.set after 7 (recipeBits sRecipe ++ []) = _
    rw [List.append_nil]
    funext i
    fin_cases i <;> rfl
  rw [recipeFrame] at recipe
  have notEmpty : z.isEmpty = false := by cases c <;> rfl
  have mode : Walk (phaseEntry .mode) (annotateFrame input context types x y z [] []) 1
      (phaseEntry .recipeS) (annotateFrame input context types x y z [] []) := by
    simpa [notEmpty] using mode_walk z input context types x y
  have built := recipe_walk sRecipe input context types x y z
  have composed := initial.link (saveC.link (saveB.link (saveA.link (mode.link (recipe.link built)))))
  let ticks := 6 + (first + (second + (third + (1 + ((recipeBits sRecipe).length + recipeCost x y z sRecipe)))))
  refine ⟨ticks, ?_, ?_⟩
  · simp only [ticks, sCost, x, y, z, recipeBits, sRecipe, List.length_cons, List.length_nil]
    omega
  · have word : applyRecipe x y z sRecipe types =
        typePrefix (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) ++ types := by
      simp [applyRecipe, sRecipe, typePrefix, x, y, z, List.append_assoc]
    change Walk (phaseEntry .s) raw ticks (phaseEntry .header)
      (frame input context (applyRecipe x y z sRecipe types)) at composed
    rw [word] at composed
    exact composed

private theorem unary_variable_packet (name : Nat) (tail : List Bool) :
    TypedSKCodec.putToken (.var name) tail =
      false :: true :: false :: (List.replicate name true ++ false :: tail) := by
  have payload := congrArg (fun xs : List Bool => xs.drop 3) (unary_atom_packet name tail)
  exact congrArg (fun xs : List Bool => false :: true :: false :: xs) payload

private def typeSize (ty : TypedSK.Ty) : Nat := (typePrefix ty).length

private def typeWeight (ty : TypedSK.Ty) : Nat := (packets (TypedSKCodec.tyTokens ty) []).length

private theorem packet_length (token : TypedSKCodec.Token) (tail : List Bool) :
    (TypedSKCodec.putToken token tail).length =
      (TypedSKCodec.putToken token []).length + tail.length := by
  cases token
  case atom n =>
    simp only [unary_atom_packet, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil]
    omega
  case var n =>
    simp only [unary_variable_packet, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil]
    omega
  all_goals simp only [TypedSKCodec.putToken, List.length_cons, List.length_nil] <;> omega

private theorem packets_length (tokens : List TypedSKCodec.Token) (tail : List Bool) :
    (packets tokens tail).length = (packets tokens []).length + tail.length := by
  induction tokens with
  | nil => simp [packets]
  | cons token rest ih =>
    change (TypedSKCodec.putToken token (packets rest tail)).length =
      (TypedSKCodec.putToken token (packets rest [])).length + tail.length
    rw [packet_length token (packets rest tail), packet_length token (packets rest []), ih,
      Nat.add_assoc]

private theorem packets_weight_append (left right : List TypedSKCodec.Token) :
    (packets (left ++ right) []).length =
      (packets left []).length + (packets right []).length := by
  rw [packet_append, packets_length]

private theorem typeWeight_atom (n : Nat) : typeWeight (.atom n) = n + 4 := by
  simp [typeWeight, TypedSKCodec.tyTokens, packets, unary_atom_packet] <;> omega

private theorem typeWeight_arrow (a b : TypedSK.Ty) :
    typeWeight (.arr a b) = typeWeight a + typeWeight b + 3 := by
  simp only [typeWeight, TypedSKCodec.tyTokens, packets_weight_append]
  rfl

private theorem typeSize_le_weight (ty : TypedSK.Ty) : typeSize ty ≤ typeWeight ty := by
  induction ty with
  | atom n => simp only [typeSize, typePrefix, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil, typeWeight_atom]; omega
  | arr a b ha hb =>
    rw [typeWeight_arrow]
    change ((true :: (typePrefix a ++ typePrefix b)) : List Bool).length ≤ _
    simp only [List.length_cons, List.length_append]
    change (typePrefix a).length ≤ typeWeight a at ha
    change (typePrefix b).length ≤ typeWeight b at hb
    omega

private theorem typeWeight_le_size (ty : TypedSK.Ty) : typeWeight ty ≤ 3 * typeSize ty := by
  induction ty with
  | atom n => simp only [typeSize, typePrefix, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil, typeWeight_atom]; omega
  | arr a b ha hb =>
    rw [typeWeight_arrow]
    change _ ≤ 3 * ((true :: (typePrefix a ++ typePrefix b)) : List Bool).length
    simp only [List.length_cons, List.length_append]
    change typeWeight a ≤ 3 * (typePrefix a).length at ha
    change typeWeight b ≤ 3 * (typePrefix b).length at hb
    omega

private theorem prefixCost_le (ty : TypedSK.Ty) : prefixCost ty ≤ 5 * typeSize ty := by
  induction ty <;> simp only [prefixCost, typeSize, typePrefix, List.length_cons, List.length_append,
    List.length_replicate, List.length_singleton] at * <;> omega

private theorem typeReadCost_le (ty : TypedSK.Ty) :
    typeReadCost ty ≤ 30 * (typeWeight ty + 1) ^ 2 := by
  induction ty with
  | atom n =>
    rw [typeWeight_atom]
    simp only [typeReadCost]
    nlinarith
  | arr a b ha hb =>
    rw [typeWeight_arrow]
    simp only [typeReadCost]
    have pa := prefixCost_le a
    have pb := prefixCost_le b
    have sa := typeSize_le_weight a
    have sb := typeSize_le_weight b
    dsimp only [typeSize] at pa pb sa sb
    nlinarith [Nat.zero_le (typeWeight a * typeWeight b)]

private def contextWeight (Γ : List TypedSK.Ty) : Nat :=
  (packets (TypedSKCodec.contextTokens Γ) []).length

private theorem contextWeight_cons (a : TypedSK.Ty) (Γ : List TypedSK.Ty) :
    contextWeight (a :: Γ) = contextWeight Γ + typeWeight a + 3 := by
  simp only [contextWeight, TypedSKCodec.contextTokens, packets_weight_append, typeWeight]
  rfl

private theorem contextLength_le (Γ : List TypedSK.Ty) :
    (contextBits Γ).length ≤ 3 * contextWeight Γ := by
  have frameLength (bits : List Bool) : (frameBits bits).length = 2 * bits.length + 1 := by
    induction bits <;> simp_all [frameBits] <;> omega
  induction Γ with
  | nil => decide
  | cons a rest ih =>
    rw [contextWeight_cons]
    simp only [contextBits, List.flatMap_cons, List.length_append, frameLength] at ⊢
    have h := typeSize_le_weight a
    dsimp only [typeSize] at h
    simp only [contextBits] at ih
    omega

private theorem contextReadCost_le (Γ : List TypedSK.Ty) :
    contextReadCost Γ ≤ 60 * (contextWeight Γ + 1) ^ 2 := by
  induction Γ with
  | nil => decide
  | cons a Γ ih =>
    rw [contextWeight_cons]
    simp only [contextReadCost]
    have h := typeReadCost_le a
    have size := typeSize_le_weight a
    dsimp only [typeSize] at size
    nlinarith [Nat.zero_le (contextWeight Γ * typeWeight a)]

private theorem prefix_le_context {Γ : List TypedSK.Ty} {ty : TypedSK.Ty}
    (h : ty ∈ Γ) : typeSize ty ≤ (contextBits Γ).length := by
  induction Γ with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.mem_cons] at h
    have frameLength (bits : List Bool) : bits.length ≤ (frameBits bits).length := by
      induction bits <;> simp_all [frameBits] <;> omega
    change _ ≤ (frameBits (typePrefix a) ++ contextBits rest).length
    rw [List.length_append]
    rcases h with rfl | h
    · exact Nat.le_trans (frameLength _) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem context_prefix_length (before after : List TypedSK.Ty) :
    (contextBits before).length ≤ (contextBits (before ++ after)).length := by
  simp only [contextBits, List.flatMap_append, List.length_append, Nat.le_add_right]

private def termWeight (t : TypedSK.Term) : Nat :=
  (packets (TypedSKCodec.termTokens t) []).length

private theorem termWeight_var (n : Nat) : termWeight (.var n) = n + 4 := by
  simp [termWeight, TypedSKCodec.termTokens, packets, unary_variable_packet] <;> omega

private theorem termWeight_k (a b : TypedSK.Ty) :
    termWeight (.k a b) = typeWeight a + typeWeight b + 3 := by
  simp only [termWeight, TypedSKCodec.termTokens, packets_weight_append, typeWeight]
  rfl

private theorem termWeight_s (a b c : TypedSK.Ty) :
    termWeight (.s a b c) = typeWeight a + typeWeight b + typeWeight c + 3 := by
  have opcodeLength : (packets [.s] []).length = 3 := rfl
  simp only [termWeight, TypedSKCodec.termTokens, packets_weight_append, typeWeight, opcodeLength]

private theorem termWeight_app (f x : TypedSK.Term) :
    termWeight (.app f x) = termWeight f + termWeight x + 3 := by
  simp only [termWeight, TypedSKCodec.termTokens, packets_weight_append]
  rfl

private theorem inferred_size (Γ : List TypedSK.Ty) (t : TypedSK.Term) (ty : TypedSK.Ty)
    (h : TypedSK.infer Γ t = some ty) :
    typeSize ty ≤ 6 * (termWeight t + (contextBits Γ).length + 1) := by
  induction t generalizing ty with
  | var n =>
    change Γ[n]? = some ty at h
    have member : ty ∈ Γ := by
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp h
      rw [← eq]
      exact List.getElem_mem _
    have bound := prefix_le_context member
    omega
  | k a b =>
    have equal : TypedSK.Ty.arr a (.arr b a) = ty := Option.some.inj h
    subst ty
    rw [termWeight_k]
    have aBound := typeSize_le_weight a
    have bBound := typeSize_le_weight b
    simp only [typeSize, typePrefix, List.length_cons, List.length_append] at *
    omega
  | s a b c =>
    have equal : TypedSK.Ty.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c)) = ty :=
      Option.some.inj h
    subst ty
    rw [termWeight_s]
    have aBound := typeSize_le_weight a
    have bBound := typeSize_le_weight b
    have cBound := typeSize_le_weight c
    simp only [typeSize, typePrefix, List.length_cons, List.length_append] at *
    omega
  | app f x hf _ =>
    cases fRead : TypedSK.infer Γ f with
    | none => simp [TypedSK.infer, fRead] at h
    | some fn =>
      cases fn with
      | atom n =>
        cases xRead : TypedSK.infer Γ x <;> simp [TypedSK.infer, fRead, xRead] at h
      | arr domain codomain =>
        cases xRead : TypedSK.infer Γ x with
        | none => simp [TypedSK.infer, fRead, xRead] at h
        | some argument =>
          by_cases agree : domain = argument
          · have same : codomain = ty := by
              simpa only [TypedSK.infer, fRead, xRead, if_pos agree, Option.some.injEq] using h
            subst ty
            have source := hf (.arr domain codomain) fRead
            rw [termWeight_app]
            simp only [typeSize, typePrefix, List.length_cons, List.length_append] at *
            omega
          · simp [TypedSK.infer, fRead, xRead, agree] at h

private theorem applyCost_le (fn argument : TypedSK.Ty) :
    applyCost fn argument ≤ 7 * (typeSize fn + typeSize argument) + 9 := by
  have pa := prefixCost_le argument
  cases fn with
  | atom n =>
    simp only [applyCost, typeSize] at *
    omega
  | arr a b =>
    have pf := prefixCost_le a
    simp only [applyCost, typeSize, typePrefix, List.length_cons, List.length_append] at *
    omega

private theorem kCost_le (a b : TypedSK.Ty) :
    kCost a b ≤ 60 * (typeWeight a + typeWeight b + 1) := by
  have sa := typeSize_le_weight a
  have sb := typeSize_le_weight b
  have pa := prefixCost_le a
  have pb := prefixCost_le b
  simp only [kCost, saveCost, recipeCost, kRecipe, List.length_nil, typeSize] at *
  omega

private theorem sCost_le (a b c : TypedSK.Ty) :
    sCost a b c ≤ 100 * (typeWeight a + typeWeight b + typeWeight c + 1) := by
  have sa := typeSize_le_weight a
  have sb := typeSize_le_weight b
  have sc := typeSize_le_weight c
  have pa := prefixCost_le a
  have pb := prefixCost_le b
  have pc := prefixCost_le c
  simp only [sCost, saveCost, recipeCost, sRecipe, typeSize] at *
  have wa : 0 < typeWeight a := by cases a <;> simp [typeWeight_atom, typeWeight_arrow] <;> omega
  omega

private def processingCost (Γ : List TypedSK.Ty) (t : TypedSK.Term) : Nat :=
  200 * ((termWeight t + 1) * (termWeight t + (contextBits Γ).length + 1))

private def TermWalk (Γ : List TypedSK.Ty) (t : TypedSK.Term) (input stack : List Bool) : Prop :=
  let start := frame (packets (TypedSKCodec.termTokens t) input) (contextBits Γ) stack
  match TypedSK.infer Γ t with
  | none => ∃ time r, time ≤ processingCost Γ t ∧
      Walk (phaseEntry .header) start time (phaseEntry .rejected) r
  | some ty => ∃ time, time ≤ processingCost Γ t ∧
      Walk (phaseEntry .header) start time (phaseEntry .header)
        (frame input (contextBits Γ) (typePrefix ty ++ stack))

private theorem term_walk (Γ : List TypedSK.Ty) (t : TypedSK.Term) (input stack : List Bool) :
    TermWalk Γ t input stack := by
  induction t generalizing input stack with
  | var n =>
    unfold TermWalk
    simp only [TypedSK.infer, TypedSKCodec.termTokens, packets, List.foldr, unary_variable_packet]
    have head := header_walk false true false (List.replicate n true ++ false :: input)
      (contextBits Γ) stack
    cases fetched : Γ[n]? with
    | none =>
      have outside : Γ.length ≤ n := List.getElem?_eq_none_iff.mp fetched
      obtain ⟨time, r, cost, result⟩ := variable_miss Γ (n - Γ.length) input stack
      have exactIndex : Γ.length + (n - Γ.length) = n := by omega
      rw [exactIndex] at result
      rw [exactIndex] at cost
      refine ⟨3 + time, r, ?_, head.link result⟩
      rw [processingCost, termWeight_var]
      nlinarith [Nat.zero_le (n * (contextBits Γ).length)]
    | some ty =>
      obtain ⟨inside, equal⟩ := List.getElem?_eq_some_iff.mp fetched
      let before := Γ.take n
      let after := Γ.drop (n + 1)
      have context : before ++ ty :: after = Γ := by
        have suffix := List.drop_eq_getElem_cons (l := Γ) inside
        rw [equal] at suffix
        change Γ.take n ++ ty :: Γ.drop (n + 1) = Γ
        rw [← suffix, List.take_append_drop]
      have index : before.length = n := by
        simp only [before, List.length_take, min_eq_left (Nat.le_of_lt inside)]
      obtain ⟨time, cost, result⟩ := variable_hit before ty after input stack
      rw [context, index] at result
      rw [index] at cost
      have beforeLength := context_prefix_length before (ty :: after)
      rw [context] at beforeLength
      have member : ty ∈ Γ := by rw [← context]; simp
      have sourceSize := prefix_le_context member
      dsimp only [typeSize] at sourceSize
      refine ⟨3 + time, ?_, head.link result⟩
      rw [processingCost, termWeight_var]
      nlinarith [Nat.zero_le (n * (contextBits Γ).length)]
  | k a b =>
    unfold TermWalk
    simp only [TypedSKCodec.termTokens, TypedSK.infer, packet_append]
    let tail := TypedSKCodec.putToken .k input
    obtain ⟨first, firstBound, initial⟩ := type_walk a (packets (TypedSKCodec.tyTokens b) tail) (contextBits Γ) stack
    obtain ⟨second, secondBound, middle⟩ := type_walk b tail (contextBits Γ) (typePrefix a ++ stack)
    have select := header_walk false true true input (contextBits Γ) (typePrefix b ++ (typePrefix a ++ stack))
    obtain ⟨last, lastBound, finish⟩ := k_walk a b input (contextBits Γ) stack
    refine ⟨_, ?_, initial.link (middle.link (select.link finish))⟩
    rw [processingCost, termWeight_k]
    have ha := typeReadCost_le a
    have hb := typeReadCost_le b
    have hk := kCost_le a b
    nlinarith [Nat.zero_le (typeWeight a * typeWeight b),
      Nat.zero_le ((typeWeight a + typeWeight b) * (contextBits Γ).length)]
  | s a b c =>
    unfold TermWalk
    simp only [TypedSKCodec.termTokens, TypedSK.infer, packet_append]
    let tail := TypedSKCodec.putToken .s input
    obtain ⟨first, firstBound, initial⟩ := type_walk a
      (packets (TypedSKCodec.tyTokens b) (packets (TypedSKCodec.tyTokens c) tail)) (contextBits Γ) stack
    obtain ⟨second, secondBound, middle⟩ := type_walk b (packets (TypedSKCodec.tyTokens c) tail) (contextBits Γ)
      (typePrefix a ++ stack)
    obtain ⟨third, thirdBound, above⟩ := type_walk c tail (contextBits Γ) (typePrefix b ++ (typePrefix a ++ stack))
    have select := header_walk true false false input (contextBits Γ)
      (typePrefix c ++ (typePrefix b ++ (typePrefix a ++ stack)))
    obtain ⟨last, lastBound, finish⟩ := s_walk a b c input (contextBits Γ) stack
    refine ⟨_, ?_, initial.link (middle.link (above.link (select.link finish)))⟩
    rw [processingCost, termWeight_s]
    have ha := typeReadCost_le a
    have hb := typeReadCost_le b
    have hc := typeReadCost_le c
    have hs := sCost_le a b c
    nlinarith [Nat.zero_le (typeWeight a * typeWeight b),
      Nat.zero_le (typeWeight a * typeWeight c), Nat.zero_le (typeWeight b * typeWeight c),
      Nat.zero_le ((typeWeight a + typeWeight b + typeWeight c) * (contextBits Γ).length)]
  | app f x left right =>
    let tail := TypedSKCodec.putToken .app input
    have pre := left (packets (TypedSKCodec.termTokens x) tail) stack
    unfold TermWalk at pre ⊢
    simp only [TypedSKCodec.termTokens, packet_append, TypedSK.infer]
    have appBudget {p q r : Nat} (hp : p ≤ processingCost Γ f)
        (hq : q ≤ processingCost Γ x) (hr : r ≤
          42 * (termWeight f + termWeight x + 2 * (contextBits Γ).length + 2) + 9) :
        p + (q + (3 + r)) ≤ processingCost Γ (.app f x) := by
      rw [processingCost, termWeight_app]
      dsimp only [processingCost] at hp hq
      nlinarith [Nat.zero_le (termWeight f * termWeight x)]
    cases funType : TypedSK.infer Γ f with
    | none =>
      rw [funType] at pre
      obtain ⟨time, out, cost, path⟩ := pre
      have bound := appBudget (q := 0) (r := 0) cost (Nat.zero_le _) (Nat.zero_le _)
      exact ⟨time, out, by omega, path⟩
    | some ty =>
      rw [funType] at pre
      obtain ⟨first, firstBound, initial⟩ := pre
      have arg := right tail (typePrefix ty ++ stack)
      unfold TermWalk at arg
      cases argType : TypedSK.infer Γ x with
      | none =>
        rw [argType] at arg
        obtain ⟨second, out, secondBound, stopped⟩ := arg
        have cost := appBudget (r := 0) firstBound secondBound (Nat.zero_le _)
        cases ty <;> exact ⟨first + second, out, by omega, initial.link stopped⟩
      | some va =>
        rw [argType] at arg
        obtain ⟨second, secondBound, middle⟩ := arg
        have select := header_walk true false true input (contextBits Γ)
          (typePrefix va ++ (typePrefix ty ++ stack))
        have applyWord := application_walk ty va input (contextBits Γ) stack
        have localBudget : applyCost ty va ≤
            42 * (termWeight f + termWeight x + 2 * (contextBits Γ).length + 2) + 9 := by
          have leftSize := inferred_size Γ f ty funType
          have rightSize := inferred_size Γ x va argType
          have available := applyCost_le ty va
          omega
        cases ty with
        | atom n =>
          obtain ⟨last, out, lastBound, mismatch⟩ := applyWord
          exact ⟨_, out, appBudget firstBound secondBound (le_trans lastBound localBudget),
            initial.link (middle.link (select.link mismatch))⟩
        | arr a b =>
          by_cases same : a = va
          · simp only [if_pos same] at applyWord ⊢
            obtain ⟨last, lastBound, result⟩ := applyWord
            exact ⟨_, appBudget firstBound secondBound (le_trans lastBound localBudget),
              initial.link (middle.link (select.link result))⟩
          · simp only [if_neg same] at applyWord ⊢
            obtain ⟨last, out, lastBound, mismatch⟩ := applyWord
            exact ⟨_, out, appBudget firstBound secondBound (le_trans lastBound localBudget),
            initial.link (middle.link (select.link mismatch))⟩

private def preflightProgram :
    StackProgram.Program Stacks (Fin (TypedSKSyntaxInput.preflight.states + 1)) :=
  StackFrame.lift ![0, 6, 7] (asProgram TypedSKSyntaxInput.preflight)

private def grammarExit (decision : Bool) : StackProgram.Op Stacks (Fin (states + 1)) :=
  .goto (stateIndex (entry (if decision then .header else .malformed)))

private theorem preflight_code (q : Fin (TypedSKSyntaxInput.preflight.states + 1)) :
    virtualProgram.code (place .preflight q) =
      StackProgram.mapOp (place .preflight) grammarExit (preflightProgram.code q) := by
  change Fin 49 at q
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem asProgram_run (m : StackMachine.Machine) (fuel : Nat)
    (q : Fin (m.states + 1)) (r : StackMachine.Registers m.stacks) :
    StackProgram.run (asProgram m) fuel q r = StackMachine.run m fuel ⟨q, r⟩ := by
  induction fuel generalizing q r with
  | zero => rfl
  | succ fuel ih =>
    have operation : (asProgram m).code q = asOp (m.code q) := rfl
    cases code : m.code q <;>
      simp only [StackProgram.run, StackProgram.step, operation, StackMachine.run, code, asOp, ih]

private def inputRegisters (input : List Bool) : StackMachine.Registers Stacks :=
  fun i => if i = 0 then input else []

private theorem grammar_accepted (Γ : List TypedSK.Ty) (t : TypedSK.Term) :
    ∃ steps, steps ≤ 21 * (TypedSKCodec.encodeInput Γ t).length + 14 ∧
      Walk (phaseEntry .preflight) (inputRegisters (TypedSKCodec.encodeInput Γ t)) steps
        (phaseEntry .header) (frame (TypedSKCodec.encodeInput Γ t) [] []) := by
  let input := TypedSKCodec.encodeInput Γ t
  let check := TypedSKSyntaxInput.preflight
  let initial := (StackMachine.initial check input).registers
  obtain ⟨fuel, budget, h⟩ := TypedSKSyntaxInput.preflight_accepts_and_clears Γ t
  have converted : StackProgram.run (asProgram check) fuel (asProgram check).start initial =
      some (true, TypedSKSyntaxInput.preflightSlots input [] []) := by
    rw [asProgram_run]
    exact h
  obtain ⟨steps, used, trace⟩ := StackProgram.run_exists_exec _ _ _ _ _ converted
  have project : StackFrame.pull ![0, 6, 7] (inputRegisters input) = initial := by
    funext i
    fin_cases i <;> rfl
  have injective : Function.Injective (![0, 6, 7] : Fin 3 → Fin 8) := by decide +kernel
  obtain ⟨registers, lifted, projected, retained⟩ :=
    StackFrame.exec_lift ![0, 6, 7] injective (asProgram check) trace (inputRegisters input) project
  have exactRegs : registers = frame input [] [] := by
    funext i
    fin_cases i
    · exact congrFun projected 0
    · exact retained 1 (by intro j; fin_cases j <;> decide)
    · exact retained 2 (by intro j; fin_cases j <;> decide)
    · exact retained 3 (by intro j; fin_cases j <;> decide)
    · exact retained 4 (by intro j; fin_cases j <;> decide)
    · exact retained 5 (by intro j; fin_cases j <;> decide)
    · exact congrFun projected 1
    · exact congrFun projected 2
  rw [exactRegs] at lifted
  exact ⟨steps, le_trans used budget, routed_walk preflightProgram (place .preflight)
    (fun decision => phaseEntry (if decision then .header else .malformed)) preflight_code lifted⟩

private theorem grammar_component (input : List Bool)
    (invalid : TypedSKCodec.decodeInput input = none) :
    ∃ steps registers, steps ≤ 21 * input.length + 14 ∧
      StackProgram.Exec preflightProgram preflightProgram.start
        (inputRegisters input) steps (false, registers) ∧ registers 0 = input := by
  obtain ⟨time, decision, out, budget, ran, kept, grammar⟩ := TypedSKSyntaxInput.preflight_run input
  have no : decision = false := by
    cases decision
    · rfl
    · obtain ⟨Γ, t, h⟩ := grammar.mp rfl
      simp only [invalid, reduceCtorEq] at h
  subst decision
  let check := TypedSKSyntaxInput.preflight
  let initial := (StackMachine.initial check input).registers
  have converted : StackProgram.run (asProgram check) time (asProgram check).start initial =
      some (false, out) := by
    rw [asProgram_run]
    exact ran
  obtain ⟨steps, fits, trace⟩ := StackProgram.run_exists_exec _ _ _ _ _ converted
  have project : StackFrame.pull ![0, 6, 7] (inputRegisters input) = initial := by
    funext i
    fin_cases i <;> rfl
  have injective : Function.Injective (![0, 6, 7] : Fin 3 → Fin 8) := by decide +kernel
  obtain ⟨registers, lifted, projected, _⟩ :=
    StackFrame.exec_lift ![0, 6, 7] injective (asProgram check) trace (inputRegisters input) project
  exact ⟨steps, registers, le_trans fits budget, lifted, (congrFun projected 0).trans kept⟩

private def malformedLabel (q : Fin 4) : Fin (states + 1) := place .malformed q

private theorem malformed_entry :
    stateIndex (entry .malformed) = malformedLabel 0 := rfl

private theorem malformed_code (q : Fin 4) :
    virtualProgram.code (malformedLabel q) =
      let ops : Vector (StackProgram.Op Stacks (Fin (states + 1))) 4 := #v[
        .pop 0 (malformedLabel 1) (malformedLabel 0) (malformedLabel 0),
        .push 0 false (malformedLabel 2), .push 0 false (malformedLabel 3), .halt false]
      ops[q] := by
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem malformed_writer (input : List Bool) (r : StackMachine.Registers Stacks)
    (h : r 0 = input) :
    ∃ out, StackProgram.Exec virtualProgram (malformedLabel 0) r (input.length + 4)
      (false, out) ∧ out 0 = [false, false] := by
  induction input generalizing r with
  | nil =>
    let empty := StackMachine.set r 0 []
    let first := StackMachine.set empty 0 [false]
    let out := StackMachine.set first 0 [false, false]
    refine ⟨out, .next (q' := malformedLabel 1) (r' := empty) ?_
      (.next (q' := malformedLabel 2) (r' := first) ?_
        (.next (q' := malformedLabel 3) (r' := out) ?_ (.halt ?_))), by simp [out]⟩
    · simp [StackProgram.step, malformed_code, h, StackMachine.branch, empty]
    · simp [StackProgram.step, malformed_code, first, empty]
    · simp [StackProgram.step, malformed_code, out, first]
    · simp [StackProgram.step, malformed_code]
  | cons bit rest ih =>
    let remaining := StackMachine.set r 0 rest
    obtain ⟨out, wrapped, frame⟩ := ih remaining (by simp [remaining])
    have pop : StackProgram.step virtualProgram (malformedLabel 0) r =
        .inr (malformedLabel 0, remaining) := by
      cases bit <;> simp [StackProgram.step, malformed_code, h, StackMachine.branch, remaining]
    exact ⟨out, by simpa only [List.length_cons, Nat.add_right_comm] using
      StackProgram.Exec.next pop wrapped, frame⟩

private def rejectedLabel (q : Fin 4) : Label := place .rejected q

private theorem rejected_entry : phaseEntry .rejected = rejectedLabel 0 := rfl

private theorem rejected_code (q : Fin 4) :
    virtualProgram.code (rejectedLabel q) =
      let ops : Vector (StackProgram.Op Stacks Label) 4 := #v[
        .pop 0 (rejectedLabel 1) (rejectedLabel 0) (rejectedLabel 0),
        .push 0 true (rejectedLabel 2), .push 0 false (rejectedLabel 3), .halt false]
      ops[q] := by
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem rejected_writer (input : List Bool) (r : Registers)
    (h : r 0 = input) :
    ∃ out, StackProgram.Exec virtualProgram (phaseEntry .rejected) r (input.length + 4)
      (false, out) ∧ out 0 = [false, true] := by
  induction input generalizing r with
  | nil =>
    let empty := StackMachine.set r 0 []
    let first := StackMachine.set empty 0 [true]
    let out := StackMachine.set first 0 [false, true]
    change ∃ out, StackProgram.Exec virtualProgram (rejectedLabel 0) r 4
      (false, out) ∧ out 0 = [false, true]
    refine ⟨out, .next (q' := rejectedLabel 1) (r' := empty) ?_
      (.next (q' := rejectedLabel 2) (r' := first) ?_
        (.next (q' := rejectedLabel 3) (r' := out) ?_ (.halt ?_))), by simp [out]⟩
    · simp [StackProgram.step, rejected_code, h, StackMachine.branch, empty]
    · simp [StackProgram.step, rejected_code, first, empty]
    · simp [StackProgram.step, rejected_code, out, first]
    · simp [StackProgram.step, rejected_code]
  | cons bit rest ih =>
    let remaining := StackMachine.set r 0 rest
    obtain ⟨out, trace, frame⟩ := ih remaining (by simp [remaining])
    have pop : StackProgram.step virtualProgram (rejectedLabel 0) r =
        .inr (rejectedLabel 0, remaining) := by
      cases bit <;> simp [StackProgram.step, rejected_code, h, StackMachine.branch, remaining]
    exact ⟨out, by simpa only [rejected_entry, List.length_cons, Nat.add_right_comm] using
      StackProgram.Exec.next pop trace, frame⟩

private abbrev ResultControl := (Fin 4 ⊕ Fin 4) ⊕ (Fin 16 ⊕ (Fin 4 ⊕ Bool))
private def resultEncoding : StackProgram.Encoding ResultControl :=
  .sum (.sum (.fin 3) (.fin 3)) (.sum (.fin 15) (.sum (.fin 3) .bool))
private def resultRegisters : Fin 3 → Fin (Stacks + 1) := ![0, 3, 4]
private def toFront : StackProgram.Program Stacks (Fin 4 ⊕ Fin 4) :=
  StackProgram.seq (StackWords.transfer 2 3) (StackWords.transfer 3 0)
private def resultProgram : StackProgram.Program Stacks ResultControl :=
  StackProgram.seq toFront (StackFrame.lift resultRegisters typeResultProgram)
private def resultLabel (q : ResultControl) : Label := place .result (resultEncoding.encode q)
private def resultExit (b : Bool) : StackProgram.Op Stacks Label :=
  if b then .halt true else .goto (phaseEntry .rejected)

private theorem result_code_raw (q : Fin 30) :
    virtualProgram.code (place .result q) =
      StackProgram.mapOp resultLabel resultExit (resultProgram.code (resultEncoding.decode q)) := by
  fin_cases q <;> apply op_eq_of_compiled_eq <;> decide +kernel

private theorem result_code (q : ResultControl) :
    virtualProgram.code (resultLabel q) =
      StackProgram.mapOp resultLabel resultExit (resultProgram.code q) := by
  have operation := result_code_raw (resultEncoding.encode q)
  rw [resultEncoding.decode_encode q] at operation
  exact operation

private def resultCost (ty : TypedSK.Ty) : Nat :=
  4 * typeSize ty + emitTime ty + 2 * (TypedSKCodec.putTokens (TypedSKCodec.tyTokens ty)).length + 11

private theorem emitTime_le (ty : TypedSK.Ty) : emitTime ty ≤ 8 * typeSize ty := by
  induction ty <;> simp only [emitTime, typeSize, typePrefix, List.length_cons,
    List.length_append, List.length_replicate, List.length_singleton] at * <;> omega

private theorem result_exec (ty : TypedSK.Ty) (Γ : List TypedSK.Ty) :
    ∃ time r, time ≤ resultCost ty ∧ StackProgram.Exec virtualProgram (phaseEntry .result)
      (frame [] (contextBits Γ) (typePrefix ty)) time (true, r) ∧
      r 0 = TypedSKCodec.encodeResult (.accepted ty) := by
  let bits := typePrefix ty
  let initial := frame [] (contextBits Γ) bits
  let mid := StackMachine.set (StackMachine.set initial 2 []) 3 bits.reverse
  let ready := frame bits (contextBits Γ) []
  have move1 : StackProgram.Exec (StackWords.transfer 2 3) 0 initial
      (2 * bits.length + 2) (true, mid) := by
    have step := StackWords.exec_transfer (k := Stacks) 2 3 (by decide) initial
    change StackProgram.Exec (StackWords.transfer 2 3) 0 initial (2 * bits.length + 2)
      (true, StackMachine.set (StackMachine.set initial 2 []) 3 (bits.reverse ++ [])) at step
    simpa only [List.append_nil, mid] using step
  have move2 : StackProgram.Exec (StackWords.transfer 3 0) 0 mid
      (2 * bits.length + 2) (true, ready) := by
    have step := StackWords.exec_transfer (k := Stacks) 3 0 (by decide) mid
    have ms : mid 3 = bits.reverse := StackMachine.set_same _ _ _
    have mr : mid 0 = [] := by change _ = _; simp [mid, initial, frame]
    have result : StackMachine.set (StackMachine.set mid 3 []) 0 (bits.reverse.reverse ++ mid 0) =
        ready := by
      rw [mr, List.append_nil, List.reverse_reverse]
      funext i
      fin_cases i <;> rfl
    rwa [ms, List.length_reverse, result] at step
  obtain ⟨outTime, outBound, small⟩ := typeResult_exec ty
  have project : StackFrame.pull resultRegisters ready = segmentSlots bits [] [] := by
    funext j
    fin_cases j <;> rfl
  have injective : Function.Injective resultRegisters := by decide +kernel
  obtain ⟨out, final, seen, _⟩ :=
    StackFrame.exec_lift resultRegisters injective typeResultProgram small ready project
  have full := StackProgram.exec_seq _ _ (StackProgram.exec_seq _ _ move1 move2) final
  let time := (2 * bits.length + 2) + (2 * bits.length + 2) + outTime
  have linked : StackProgram.Exec virtualProgram (phaseEntry .result) initial (time + 0) (true, out) := by
    apply StackProgram.exec_link resultProgram virtualProgram resultLabel full
      (routed_next resultProgram resultLabel resultExit result_code)
    intro q registers h
    cases code : resultProgram.code q <;>
      simp only [StackProgram.step, code, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    apply StackProgram.Exec.halt
    simp only [StackProgram.step, result_code, code, StackProgram.mapOp, resultExit, if_true]
  refine ⟨time, out, ?_, by simpa only [Nat.add_zero] using linked, congrFun seen 0⟩
  simp only [time, bits, resultCost, typeSize]
  omega

/-- On malformed raw input the actual checker terminates with the
canonical malformed code. The semantic phase is never entered. -/
theorem checker_malformed (input : List Bool) (invalid : TypedSKCodec.decodeInput input = none) :
    ∃ steps registers, steps ≤ 22 * input.length + 18 ∧
      StackMachine.runInput checker steps input = some (false, registers) ∧
      registers 0 = TypedSKCodec.encodeResult .malformed := by
  obtain ⟨pre, registers, bound, run, preserved⟩ := grammar_component input invalid
  obtain ⟨out, wrote, payload⟩ := malformed_writer input registers preserved
  have prefixWalk := routed_walk preflightProgram (place .preflight)
    (fun decision => phaseEntry (if decision then .header else .malformed)) preflight_code run
  change Walk (place .preflight preflightProgram.start) (inputRegisters input) pre
    (malformedLabel 0) registers at prefixWalk
  have trace : StackProgram.Exec virtualProgram (place .preflight preflightProgram.start)
      (inputRegisters input) (pre + (input.length + 4)) (false, out) :=
    prefixWalk.finish wrote
  have permutation : Function.Injective physicalSlots := by
    change ∀ a b : Fin 8, physicalSlots a = physicalSlots b → a = b
    decide +kernel
  have initial : StackFrame.pull physicalSlots (StackMachine.initial checker input).registers =
      inputRegisters input := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨final, actual, agrees, _⟩ :=
    StackFrame.exec_lift physicalSlots permutation virtualProgram trace
      (StackMachine.initial checker input).registers initial
  have runChecker := StackProgram.compile_exec (.fin states) actual
  exact ⟨_, final, by omega, runChecker, (congrFun agrees 0).trans payload⟩

private theorem packets_exact (tokens : List TypedSKCodec.Token) :
    packets tokens [] = TypedSKCodec.putTokens tokens := by
  induction tokens with
  | nil => rfl
  | cons token rest ih =>
    change TypedSKCodec.putToken token (packets rest []) =
      TypedSKCodec.putToken token (TypedSKCodec.putTokens rest)
    rw [ih]

private theorem physical_stack_run (input : List Bool) {time : Nat} {decision : Bool} {r : Registers}
    (ran : StackProgram.Exec virtualProgram (phaseEntry .preflight) (inputRegisters input)
      time (decision, r)) :
    ∃ registers, StackMachine.runInput checker time input = some (decision, registers) ∧
      registers 0 = r 0 := by
  have permutation : Function.Injective physicalSlots := by decide +kernel
  have initial : StackFrame.pull physicalSlots (StackMachine.initial checker input).registers =
      inputRegisters input := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨out, actual, same, _⟩ := StackFrame.exec_lift physicalSlots permutation virtualProgram
    ran (StackMachine.initial checker input).registers initial
  exact ⟨out, StackProgram.compile_exec (.fin states) actual, congrFun same 0⟩

private theorem frame_weights (Γ : List TypedSK.Ty) (t : TypedSK.Term) :
    (TypedSKCodec.encodeInput Γ t).length = contextWeight Γ + termWeight t := by
  simp only [TypedSKCodec.encodeInput, ← packets_exact, packets_weight_append,
    contextWeight, termWeight]

private theorem context_cost_within (Γ : List TypedSK.Ty) (t : TypedSK.Term) :
    contextReadCost Γ ≤ 60 * ((TypedSKCodec.encodeInput Γ t).length + 1) ^ 2 := by
  rw [frame_weights]
  have saved := contextReadCost_le Γ
  nlinarith [Nat.zero_le (contextWeight Γ * termWeight t)]

private theorem term_cost_within (Γ : List TypedSK.Ty) (t : TypedSK.Term) :
    processingCost Γ t ≤ 600 * ((TypedSKCodec.encodeInput Γ t).length + 1) ^ 2 := by
  let n := (TypedSKCodec.encodeInput Γ t).length
  have length := frame_weights Γ t
  have context := contextLength_le Γ
  have first : termWeight t + 1 ≤ n + 1 := by dsimp only [n]; omega
  have second : termWeight t + (contextBits Γ).length + 1 ≤ 3 * (n + 1) := by
    dsimp only [n]
    omega
  have product := Nat.mul_le_mul first second
  dsimp only [processingCost]
  change _ ≤ 600 * (n + 1) ^ 2
  calc
    _ ≤ 200 * ((n + 1) * (3 * (n + 1))) := Nat.mul_le_mul_left _ product
    _ = _ := by ring

private theorem result_cost_within (Γ : List TypedSK.Ty) (t : TypedSK.Term) (ty : TypedSK.Ty)
    (h : TypedSK.infer Γ t = some ty) :
    resultCost ty ≤ 324 * ((TypedSKCodec.encodeInput Γ t).length + 1) + 11 := by
  have size := inferred_size Γ t ty h
  have context := contextLength_le Γ
  have frame := frame_weights Γ t
  have emitted := emitTime_le ty
  have words := typeWeight_le_size ty
  simp only [typeWeight, packets_exact] at words
  dsimp only [resultCost]
  omega

/-- A single bound in the raw input length counts stack instructions in
every branch, including a complete annotated type in the result. -/
def stackBudget (inputLength : Nat) : Nat := 4000 * (inputLength + 1) ^ 2

/-- The actual controller terminates on each raw bit stream. Its Boolean
and result bytes are those of the codec and the annotated type checker. -/
theorem checker_total (input : List Bool) :
    ∃ time registers, time ≤ stackBudget input.length ∧
      StackMachine.runInput checker time input =
        some ((match TypedSKCodec.checkInput input with
          | .accepted _ => true
          | .malformed => false
          | .rejected => false), registers) ∧
      registers 0 = TypedSKCodec.encodeResult (TypedSKCodec.checkInput input) := by
  cases decoded : TypedSKCodec.decodeInput input with
  | none =>
    obtain ⟨time, registers, cap, run, output⟩ := checker_malformed input decoded
    refine ⟨time, registers, ?_, ?_, ?_⟩
    · simp only [stackBudget]
      nlinarith [Nat.zero_le (input.length * input.length)]
    · simpa only [TypedSKCodec.checkInput, decoded] using run
    · simpa only [TypedSKCodec.checkInput, decoded] using output
  | some pair =>
    obtain ⟨Γ, t⟩ := pair
    have original := (TypedSKCodec.decodeInput_exact input Γ t).mp decoded
    subst input
    let raw := TypedSKCodec.encodeInput Γ t
    have packetsRaw : raw = packets (TypedSKCodec.contextTokens Γ)
        (packets (TypedSKCodec.termTokens t) []) := by
      simpa only [raw, TypedSKCodec.encodeInput, packets_exact] using
        (packet_append (TypedSKCodec.contextTokens Γ) (TypedSKCodec.termTokens t) [])
    obtain ⟨grammarTime, grammarBound, grammar⟩ := grammar_accepted Γ t
    obtain ⟨contextTime, contextBound, loaded⟩ :=
      context_walk Γ (packets (TypedSKCodec.termTokens t) [])
    rw [← packetsRaw] at loaded
    have parsed := grammar.link loaded
    have evaluated := term_walk Γ t [] []
    unfold TermWalk at evaluated
    have answer : TypedSKCodec.checkInput raw = (match TypedSK.infer Γ t with
        | none => .rejected
        | some ty => .accepted ty) := TypedSKCodec.checkInput_encodeInput Γ t
    change ∃ time registers, time ≤ stackBudget raw.length ∧ StackMachine.runInput checker time raw =
        some ((match TypedSKCodec.checkInput raw with
          | .accepted _ => true
          | .malformed => false
          | .rejected => false), registers) ∧
      registers 0 = TypedSKCodec.encodeResult (TypedSKCodec.checkInput raw)
    rw [answer]
    have contextCost := context_cost_within Γ t
    have termCost := term_cost_within Γ t
    change grammarTime ≤ 21 * raw.length + 14 at grammarBound
    change contextReadCost Γ ≤ 60 * (raw.length + 1) ^ 2 at contextCost
    change processingCost Γ t ≤ 600 * (raw.length + 1) ^ 2 at termCost
    cases inferred : TypedSK.infer Γ t with
    | none =>
      rw [inferred] at evaluated
      obtain ⟨used, error, usedBound, rejected⟩ := evaluated
      obtain ⟨final, wrote, payload⟩ := rejected_writer (error 0) error rfl
      have all := (parsed.link rejected).finish wrote
      obtain ⟨registers, ran, output⟩ := physical_stack_run raw all
      have residual := (parsed.link rejected).register_length 0
      change (error 0).length ≤ raw.length + (grammarTime + contextTime + used) at residual
      refine ⟨_, registers, ?_, ran, output.trans payload⟩
      change grammarTime + contextTime + used + ((error 0).length + 4) ≤ stackBudget raw.length
      simp only [stackBudget]
      nlinarith [Nat.zero_le (raw.length * raw.length)]
    | some ty =>
      simp only [inferred, List.append_nil] at evaluated
      obtain ⟨used, usedBound, processed⟩ := evaluated
      have eof := header_at_end (contextBits Γ) (typePrefix ty)
      obtain ⟨finished, final, finishBound, wrote, payload⟩ := result_exec ty Γ
      have all := (parsed.link (processed.link eof)).finish wrote
      obtain ⟨registers, ran, output⟩ := physical_stack_run raw all
      have outputCost := result_cost_within Γ t ty inferred
      change resultCost ty ≤ 324 * (raw.length + 1) + 11 at outputCost
      refine ⟨_, registers, ?_, ran, output.trans payload⟩
      change grammarTime + contextTime + (used + 1) + finished ≤ stackBudget raw.length
      simp only [stackBudget]
      nlinarith [Nat.zero_le (raw.length * raw.length)]

end D5.S0.Rewriting.TypedSKCheckMachine
