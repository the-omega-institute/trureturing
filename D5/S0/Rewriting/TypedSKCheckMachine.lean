/- GID: D5/S0/Rewriting/TypedSKCheckMachine
   generality: I
   mirror-B: none(waiver:finite-state-control)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed stack controller reads the annotated SK bit stream and emits the original result code. -/

import D5.S0.Rewriting.TypedSKCheckAnnotations
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKCheckMachine

open Complexity
open D5.S0.Rewriting.TypedSKStackCompile

private theorem emitted_size : emitted.length = states + 1 := by
  decide +kernel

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

private theorem Walk.finish {a b : Label} {r s : Registers} {p q : Nat}
    {result : Bool × Registers} (pre : Walk a r p b s)
    (rest : StackProgram.Exec virtualProgram b s q result) :
    StackProgram.Exec virtualProgram a r (p + q) result := by
  induction pre with
  | same => simpa only [Nat.zero_add] using rest
  | next edge _ ih =>
    simpa only [Nat.add_right_comm] using StackProgram.Exec.next edge (ih rest)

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
