/- GID: D5/S0/Rewriting/TypedSKCheckAnnotations
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKCheckAnnotations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed routes, annotation frames and K and S constructor recipes for the typed SK checker. -/

import D5.S0.Rewriting.TypedSKCheckRouting

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKCheckMachine

open Complexity
open D5.S0.Rewriting.TypedSKStackCompile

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

inductive Annotation where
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

def RecipeCommand := Option Annotation

private def recipeBits : List RecipeCommand → List Bool
  | [] => []
  | some .first :: rest => false :: false :: recipeBits rest
  | some .second :: rest => false :: true :: recipeBits rest
  | some .third :: rest => true :: false :: recipeBits rest
  | none :: rest => true :: true :: recipeBits rest

def kRecipe : List RecipeCommand :=
  [.some .first, .some .second, none, .some .first, none]

def sRecipe : List RecipeCommand :=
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

def recipeCost (a b c : List Bool) : List RecipeCommand → Nat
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

def saveCost (ty : TypedSK.Ty) : Nat :=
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

def kCost (a b : TypedSK.Ty) : Nat :=
  15 + saveCost a + saveCost b + recipeCost (typePrefix a) (typePrefix b) [] kRecipe

theorem k_walk (a b : TypedSK.Ty) (input context types : List Bool) :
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

def sCost (a b c : TypedSK.Ty) : Nat :=
  33 + saveCost a + saveCost b + saveCost c +
    recipeCost (typePrefix a) (typePrefix b) (typePrefix c) sRecipe

theorem s_walk (a b c : TypedSK.Ty) (input context types : List Bool) :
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

end D5.S0.Rewriting.TypedSKCheckMachine
