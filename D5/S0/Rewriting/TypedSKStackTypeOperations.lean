/- GID: D5/S0/Rewriting/TypedSKStackTypeOperations
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKStackTypeOperations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The stack programs construct annotated types and implement the type check for application. -/

import D5.S0.Computability.BinaryMachine.StackFrame
import D5.S0.Rewriting.TypedSKStackStorage

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKStackCompile

open Complexity
open scoped SegmentSlots

/-- Check one application on the internal type stack. Register 0 contains
the function type, register 1 the argument, and register 2 starts empty.
A matching comparison leaves the codomain and both unconsumed suffixes. -/
def typeApplicationProgram : StackProgram.Program 2 (Fin 13) where
  start := 0
  code q :=
    let table : Vector (StackProgram.Op 2 (Fin 13)) 13 := #v[
      .pop 0 12 12 1, .push 2 true 2, .pop 2 11 12 3,
      .pop 0 12 4 7, .pop 1 12 5 12, .pop 0 12 6 8,
      .pop 1 12 2 12, .pop 1 12 12 9, .pop 1 12 12 5,
      .push 2 true 10, .push 2 true 2, .halt true, .halt false]
    table[q]

private theorem application_same_name (n fuel : Nat) (xs ys pending : List Bool) :
    StackProgram.run typeApplicationProgram (fuel + (2 * n + 2)) 5
      (segmentSlots (List.replicate n true ++ false :: xs)
        (List.replicate n true ++ false :: ys) pending) =
    StackProgram.run typeApplicationProgram fuel 2 (segmentSlots xs ys pending) := by
  induction n with
  | zero => simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch]
  | succ n ih =>
    have time : fuel + (2 * n.succ + 2) = (fuel + (2 * n + 2)) + 2 := by omega
    rw [time]
    simpa [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
      List.replicate_succ] using ih

private theorem application_same_tree (a : TypedSK.Ty) (fuel : Nat)
    (xs ys pending : List Bool) :
    StackProgram.run typeApplicationProgram (fuel + prefixCost a) 2
      (segmentSlots (typePrefix a ++ xs) (typePrefix a ++ ys) (true :: pending)) =
    StackProgram.run typeApplicationProgram fuel 2 (segmentSlots xs ys pending) := by
  induction a generalizing fuel xs ys pending with
  | atom n =>
    have time : fuel + prefixCost (.atom n) = (fuel + (2 * n + 2)) + 3 := by
      simp only [prefixCost]
      omega
    rw [time]
    simpa [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
      typePrefix, List.append_assoc] using application_same_name n fuel xs ys pending
  | arr a b ha hb =>
    have time : fuel + prefixCost (.arr a b) = (fuel + prefixCost b + prefixCost a) + 5 := by
      simp only [prefixCost]
      omega
    rw [time]
    have openArrow :
        StackProgram.run typeApplicationProgram (((fuel + prefixCost b) + prefixCost a) + 5) 2
          (segmentSlots (typePrefix (.arr a b) ++ xs) (typePrefix (.arr a b) ++ ys)
            (true :: pending)) =
        StackProgram.run typeApplicationProgram ((fuel + prefixCost b) + prefixCost a) 2
          (segmentSlots (typePrefix a ++ (typePrefix b ++ xs))
            (typePrefix a ++ (typePrefix b ++ ys)) (true :: true :: pending)) := by
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        typePrefix, List.append_assoc]
    rw [openArrow, ha, hb]

private theorem application_distinct_name (n m extra : Nat) (xs ys pending : List Bool)
    (different : n ≠ m) :
    (StackProgram.run typeApplicationProgram ((2 * n + 3) + extra) 5
      (segmentSlots (List.replicate n true ++ false :: xs)
        (List.replicate m true ++ false :: ys) pending)).map Prod.fst = some false := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact (different rfl).elim
    | succ m =>
      have time : (2 * 0 + 3) + extra = extra + 3 := by omega
      rw [time]
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero =>
      have time : (2 * n.succ + 3) + extra = (2 * n + extra + 2) + 3 := by omega
      rw [time]
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        List.replicate_succ]
    | succ m =>
      have time : (2 * n.succ + 3) + extra = ((2 * n + 3) + extra) + 2 := by omega
      rw [time]
      simpa [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        List.replicate_succ] using ih m (fun h => different (congrArg Nat.succ h))

private theorem application_distinct_tree (a b : TypedSK.Ty) (extra : Nat)
    (xs ys pending : List Bool) (different : a ≠ b) :
    (StackProgram.run typeApplicationProgram ((prefixCost a + 1) + extra) 2
      (segmentSlots (typePrefix a ++ xs) (typePrefix b ++ ys)
        (true :: pending))).map Prod.fst = some false := by
  induction a generalizing b extra xs ys pending with
  | atom n =>
    cases b with
    | atom m =>
      have time : (prefixCost (.atom n) + 1) + extra = ((2 * n + 3) + extra) + 3 := by
        simp only [prefixCost]
        omega
      rw [time]
      simpa [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        typePrefix, List.append_assoc] using
        application_distinct_name n m extra xs ys pending
          (fun h => different (congrArg TypedSK.Ty.atom h))
    | arr b c =>
      have time : (prefixCost (.atom n) + 1) + extra = (2 * n + extra + 2) + 4 := by
        simp only [prefixCost]
        omega
      rw [time]
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        typePrefix]
  | arr a c ha hc =>
    cases b with
    | atom n =>
      have time : (prefixCost (.arr a c) + 1) + extra =
          (prefixCost a + prefixCost c + extra + 2) + 4 := by
        simp only [prefixCost]
        omega
      rw [time]
      simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
        typePrefix]
    | arr b d =>
      let fuel := (prefixCost a + 1) + (prefixCost c + extra)
      have time : (prefixCost (.arr a c) + 1) + extra = fuel + 5 := by
        simp only [fuel, prefixCost]
        omega
      rw [time]
      have openArrow :
          StackProgram.run typeApplicationProgram (fuel + 5) 2
            (segmentSlots (typePrefix (.arr a c) ++ xs) (typePrefix (.arr b d) ++ ys)
              (true :: pending)) =
          StackProgram.run typeApplicationProgram fuel 2
            (segmentSlots (typePrefix a ++ (typePrefix c ++ xs))
              (typePrefix b ++ (typePrefix d ++ ys)) (true :: true :: pending)) := by
        simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
          typePrefix, List.append_assoc]
      rw [openArrow]
      by_cases same : a = b
      · subst b
        have allocate : fuel = ((prefixCost c + 1) + extra) + prefixCost a := by
          unfold fuel
          omega
        rw [allocate, application_same_tree]
        exact hc d extra xs ys pending (fun h => different (congrArg (TypedSK.Ty.arr a) h))
      · exact ha b (prefixCost c + extra) (typePrefix c ++ xs) (typePrefix d ++ ys)
          (true :: pending) same

/-- On complete internal types, the finite application program halts and
reports whether the domain equals the argument. Success preserves the entire
codomain, the suffixes of both inputs, and the empty temporary register. -/
theorem typeApplication_arrow (domain codomain argument : TypedSK.Ty) (xs ys : List Bool) :
    let fuel := prefixCost domain + 4
    let result := StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
      (segmentSlots (typePrefix (.arr domain codomain) ++ xs) (typePrefix argument ++ ys) [])
    result.map Prod.fst = some (decide (domain = argument)) ∧
      (domain = argument →
        result = some (true, segmentSlots (typePrefix codomain ++ xs) ys [])) := by
  dsimp only
  have time : prefixCost domain + 4 = (prefixCost domain + 2) + 2 := by omega
  rw [time]
  have enter :
      StackProgram.run typeApplicationProgram ((prefixCost domain + 2) + 2)
        typeApplicationProgram.start
        (segmentSlots (typePrefix (.arr domain codomain) ++ xs) (typePrefix argument ++ ys) []) =
      StackProgram.run typeApplicationProgram (prefixCost domain + 2) 2
        (segmentSlots (typePrefix domain ++ (typePrefix codomain ++ xs))
          (typePrefix argument ++ ys) [true]) := by
    simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch,
      typePrefix, List.append_assoc]
  rw [enter]
  by_cases same : domain = argument
  · subst argument
    rw [Nat.add_comm (prefixCost domain) 2, application_same_tree]
    simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch]
  · have fail := application_distinct_tree domain argument 1 (typePrefix codomain ++ xs) ys [] same
    have fuel : (prefixCost domain + 1) + 1 = prefixCost domain + 2 := by omega
    rw [fuel] at fail
    exact ⟨by simpa [same] using fail, fun h => (same h).elim⟩

/-- A complete atomic type in the function slot is rejected at once. -/
theorem typeApplication_atom (name : Nat) (xs argument : List Bool) :
    (StackProgram.run typeApplicationProgram 2 typeApplicationProgram.start
      (segmentSlots (typePrefix (.atom name) ++ xs) argument [])).map Prod.fst = some false := by
  simp [StackProgram.run, StackProgram.step, typeApplicationProgram, StackMachine.branch, typePrefix]

def arrowSlots (stack right left pending : List Bool) : StackMachine.Registers 3 :=
  fun r => if r = 0 then stack else if r = 1 then right else if r = 2 then left else pending

private def rightSplitSlot : Fin 3 → Fin 4 := ![0, 1, 3]
private def leftSplitSlot : Fin 3 → Fin 4 := ![0, 2, 3]

private def pushArrow {k : Nat} (dst : Fin (k + 1)) : StackProgram.Program k Bool where
  start := false
  code q := if q then .halt true else .push dst true true

private theorem pushArrow_exec {k : Nat} (dst : Fin (k + 1)) (r : StackMachine.Registers k) :
    StackProgram.Exec (pushArrow dst) false r 2
      (true, StackMachine.set r dst (true :: r dst)) :=
  .next rfl (.halt rfl)

/-- The postfix arrow instruction consumes two whole internal types from the
stack and puts their prefix encoding in function order. The three scratch
registers end empty. -/
def typeArrowProgram : StackProgram.Program 3 (Fin 12 ⊕ (Fin 12 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ Bool)))) :=
  StackProgram.seq (StackFrame.lift rightSplitSlot typeSegmentProgram)
    (StackProgram.seq (StackFrame.lift leftSplitSlot typeSegmentProgram)
      (StackProgram.seq (StackWords.transfer 1 0)
        (StackProgram.seq (StackWords.transfer 2 0) (pushArrow 0))))

private theorem right_split_exec (b : TypedSK.Ty) (stack left : List Bool) :
    ∃ steps, steps ≤ (2 + prefixCost b) + 1 ∧
      StackProgram.Exec (StackFrame.lift rightSplitSlot typeSegmentProgram) typeSegmentProgram.start
        (arrowSlots (typePrefix b ++ stack) [] left []) steps
        (true, arrowSlots stack (typePrefix b).reverse left []) := by
  obtain ⟨steps, bound, verified⟩ := StackProgram.run_exists_exec _ _ _ _ _ (typeSegment_run b stack [])
  have injective : Function.Injective rightSplitSlot := by
    change ∀ x y : Fin 3, rightSplitSlot x = rightSplitSlot y → x = y
    decide +kernel
  have input : StackFrame.pull rightSplitSlot (arrowSlots (typePrefix b ++ stack) [] left []) =
      segmentSlots (typePrefix b ++ stack) [] [] := by
    funext r
    fin_cases r <;> rfl
  obtain ⟨out, executed, projection, retained⟩ := StackFrame.exec_lift rightSplitSlot injective
    typeSegmentProgram verified _ input
  have unchanged : out 2 = left := retained 2 (by intro r; fin_cases r <;> decide)
  have at0 := congrFun projection (0 : Fin 3)
  have at1 := congrFun projection (1 : Fin 3)
  have at3 := congrFun projection (2 : Fin 3)
  change out 1 = (typePrefix b).reverse ++ [] at at1
  rw [List.append_nil] at at1
  have exactOut : out = arrowSlots stack (typePrefix b).reverse left [] := by
    funext r
    fin_cases r
    · exact at0
    · exact at1
    · exact unchanged
    · exact at3
  exact ⟨steps, bound, exactOut ▸ executed⟩

private theorem left_split_exec (a : TypedSK.Ty) (stack right : List Bool) :
    ∃ steps, steps ≤ (2 + prefixCost a) + 1 ∧
      StackProgram.Exec (StackFrame.lift leftSplitSlot typeSegmentProgram) typeSegmentProgram.start
        (arrowSlots (typePrefix a ++ stack) right [] []) steps
        (true, arrowSlots stack right (typePrefix a).reverse []) := by
  obtain ⟨steps, bound, verified⟩ := StackProgram.run_exists_exec _ _ _ _ _ (typeSegment_run a stack [])
  have injective : Function.Injective leftSplitSlot := by
    change ∀ x y : Fin 3, leftSplitSlot x = leftSplitSlot y → x = y
    decide +kernel
  have input : StackFrame.pull leftSplitSlot (arrowSlots (typePrefix a ++ stack) right [] []) =
      segmentSlots (typePrefix a ++ stack) [] [] := by
    funext r
    fin_cases r <;> rfl
  obtain ⟨out, executed, projection, retained⟩ := StackFrame.exec_lift leftSplitSlot injective
    typeSegmentProgram verified _ input
  have unchanged : out 1 = right := retained 1 (by intro r; fin_cases r <;> decide)
  have at0 := congrFun projection (0 : Fin 3)
  have at2 := congrFun projection (1 : Fin 3)
  have at3 := congrFun projection (2 : Fin 3)
  change out 2 = (typePrefix a).reverse ++ [] at at2
  rw [List.append_nil] at at2
  have exactOut : out = arrowSlots stack right (typePrefix a).reverse [] := by
    funext r
    fin_cases r
    · exact at0
    · exact unchanged
    · exact at2
    · exact at3
  exact ⟨steps, bound, exactOut ▸ executed⟩

/-- The fixed postfix instruction preserves the stack suffix and implements
the full arrow constructor, with a bound in the two input types' lengths. -/
theorem typeArrow_exec (a b : TypedSK.Ty) (stack : List Bool) :
    ∃ steps, steps ≤ prefixCost a + prefixCost b +
      2 * ((typePrefix a).length + (typePrefix b).length) + 12 ∧
      StackProgram.Exec typeArrowProgram typeArrowProgram.start
        (arrowSlots (typePrefix b ++ (typePrefix a ++ stack)) [] [] []) steps
        (true, arrowSlots (typePrefix (.arr a b) ++ stack) [] [] []) := by
  obtain ⟨nr, br, hr⟩ := right_split_exec b (typePrefix a ++ stack) []
  obtain ⟨nl, bl, hl⟩ := left_split_exec a stack (typePrefix b).reverse
  let upper := arrowSlots stack (typePrefix b).reverse (typePrefix a).reverse []
  let lower := arrowSlots (typePrefix b ++ stack) [] (typePrefix a).reverse []
  let both := arrowSlots (typePrefix a ++ (typePrefix b ++ stack)) [] [] []
  have rightBack : StackProgram.Exec (StackWords.transfer (k := 3) 1 0) 0 upper
      (2 * (typePrefix b).length + 2) (true, lower) := by
    have h := StackWords.exec_transfer 1 0 (by decide) upper
    have output : StackMachine.set (StackMachine.set upper 1 []) 0 ((upper 1).reverse ++ upper 0) =
        lower := by
      funext r
      fin_cases r <;> simp [upper, lower, arrowSlots, StackMachine.set]
    rw [output] at h
    simpa [upper, arrowSlots] using h
  have leftBack : StackProgram.Exec (StackWords.transfer (k := 3) 2 0) 0 lower
      (2 * (typePrefix a).length + 2) (true, both) := by
    have h := StackWords.exec_transfer 2 0 (by decide) lower
    have output : StackMachine.set (StackMachine.set lower 2 []) 0 ((lower 2).reverse ++ lower 0) =
        both := by
      funext r
      fin_cases r <;> simp [lower, both, arrowSlots, StackMachine.set]
    rw [output] at h
    simpa [lower, arrowSlots] using h
  have finish : StackProgram.Exec (pushArrow 0) false both 2
      (true, arrowSlots (typePrefix (.arr a b) ++ stack) [] [] []) := by
    have output : StackMachine.set both 0 (true :: both 0) =
        arrowSlots (typePrefix (.arr a b) ++ stack) [] [] [] := by
      funext r
      fin_cases r <;>
        simp [both, arrowSlots, StackMachine.set, typePrefix, List.append_assoc]
    rw [← output]
    exact pushArrow_exec 0 both
  have all := StackProgram.exec_seq _ _ hr (StackProgram.exec_seq _ _ hl
    (StackProgram.exec_seq _ _ rightBack (StackProgram.exec_seq _ _ leftBack finish)))
  exact ⟨nr + (nl + ((2 * (typePrefix b).length + 2) +
    ((2 * (typePrefix a).length + 2) + 2))), by omega, all⟩

private def appendAnnotation {k : Nat} (src dst scratch : Fin (k + 1)) :
    StackProgram.Program k (Fin 4 ⊕ Fin 6) :=
  StackProgram.seq (StackWords.transfer src scratch) (StackWords.scatter scratch src dst false true)

private theorem appendAnnotation_exec {k : Nat} (src dst scratch : Fin (k + 1))
    (srcDst : src ≠ dst) (srcTemp : src ≠ scratch) (dstTemp : dst ≠ scratch)
    (r : StackMachine.Registers k) (empty : r scratch = []) :
    StackProgram.Exec (appendAnnotation src dst scratch) (.inl 0) r
      (5 * (r src).length + 4) (true, StackMachine.set r dst (r src ++ r dst)) := by
  let step := StackMachine.set (StackMachine.set r src []) scratch ((r src).reverse ++ r scratch)
  have transfer := StackWords.exec_transfer src scratch srcTemp r
  have scatter := StackWords.exec_scatter scratch src dst (Ne.symm srcTemp) (Ne.symm dstTemp)
    srcDst false true step
  let output := StackMachine.set (StackMachine.set (StackMachine.set step scratch []) src
    ((step scratch).reverse ++ step src)) dst
    ((step scratch).reverse.map (StackWords.mapBit false true) ++ step dst)
  have identity (word : List Bool) : word.map (StackWords.mapBit false true) = word := by
    induction word with
    | nil => rfl
    | cons bit rest ih => simp only [List.map_cons, StackWords.mapBit_identity, ih]
  have restore : output = StackMachine.set r dst (r src ++ r dst) := by
    funext a
    by_cases onTarget : a = dst
    · subst a
      simp [output, step, empty, dstTemp, Ne.symm srcDst, identity]
    · by_cases onSource : a = src
      · subst a
        simp [output, step, empty, srcTemp, srcDst]
      · by_cases onTemp : a = scratch
        · subst a
          simp [output, step, StackMachine.set, empty, Ne.symm dstTemp, Ne.symm srcTemp]
        · simp [output, step, StackMachine.set, onTarget, onSource, onTemp]
  have time : (2 * (r src).length + 2) + (3 * (step scratch).length + 2) =
      5 * (r src).length + 4 := by
    simp [step, empty]
    omega
  have both := StackProgram.exec_seq _ _ transfer scatter
  change StackProgram.Exec (appendAnnotation src dst scratch) (.inl 0) r
    ((2 * (r src).length + 2) + (3 * (step scratch).length + 2)) (true, output) at both
  rw [time, restore] at both
  exact both

private abbrev AnnotationControl := Fin 4 ⊕ Fin 6
private abbrev KControl := AnnotationControl ⊕ (AnnotationControl ⊕ (Bool ⊕ (AnnotationControl ⊕ Bool)))

/-- The K instruction constructs the complete annotated type from the two
unbounded annotation frames. Registers 1 and 2 retain their values. -/
def typeKProgram : StackProgram.Program 3 KControl :=
  StackProgram.seq (appendAnnotation 1 0 3) (StackProgram.seq (appendAnnotation 2 0 3)
    (StackProgram.seq (pushArrow 0) (StackProgram.seq (appendAnnotation 1 0 3) (pushArrow 0))))

private theorem k_put (stack a b word : List Bool) :
    StackMachine.set (arrowSlots stack a b []) 0 word = arrowSlots word a b [] := by
  funext r
  fin_cases r <;> rfl

private theorem k_copy_a (stack a b : List Bool) :
    StackProgram.Exec (appendAnnotation (k := 3) 1 0 3) (.inl 0) (arrowSlots stack a b [])
      (5 * a.length + 4) (true, arrowSlots (a ++ stack) a b []) := by
  have exec := appendAnnotation_exec (k := 3) 1 0 3 (by decide) (by decide) (by decide)
    (arrowSlots stack a b []) rfl
  exact k_put stack a b (a ++ stack) ▸ exec

private theorem k_copy_b (stack a b : List Bool) :
    StackProgram.Exec (appendAnnotation (k := 3) 2 0 3) (.inl 0) (arrowSlots stack a b [])
      (5 * b.length + 4) (true, arrowSlots (b ++ stack) a b []) := by
  have exec := appendAnnotation_exec (k := 3) 2 0 3 (by decide) (by decide) (by decide)
    (arrowSlots stack a b []) rfl
  exact k_put stack a b (b ++ stack) ▸ exec

private theorem k_push (stack a b : List Bool) :
    StackProgram.Exec (pushArrow (k := 3) 0) false (arrowSlots stack a b []) 2
      (true, arrowSlots (true :: stack) a b []) := by
  exact k_put stack a b (true :: stack) ▸ pushArrow_exec 0 (arrowSlots stack a b [])

/-- This real K instruction appends its instantiated type to the type stack.
Its exact time is linear in the complete annotations. -/
theorem typeK_exec (a b : TypedSK.Ty) (stack : List Bool) :
    StackProgram.Exec typeKProgram typeKProgram.start
      (arrowSlots stack (typePrefix a) (typePrefix b) [])
      (10 * (typePrefix a).length + 5 * (typePrefix b).length + 16)
      (true, arrowSlots (typePrefix (.arr a (.arr b a)) ++ stack) (typePrefix a) (typePrefix b) []) := by
  let x := typePrefix a
  let y := typePrefix b
  have a1 := k_copy_a stack x y
  have b1 := k_copy_b (x ++ stack) x y
  have middle := k_push (y ++ (x ++ stack)) x y
  have a2 := k_copy_a (true :: (y ++ (x ++ stack))) x y
  have outer := k_push (x ++ (true :: (y ++ (x ++ stack)))) x y
  have exec := StackProgram.exec_seq _ _ a1 (StackProgram.exec_seq _ _ b1
    (StackProgram.exec_seq _ _ middle (StackProgram.exec_seq _ _ a2 outer)))
  have time : (5 * x.length + 4) + ((5 * y.length + 4) + (2 + ((5 * x.length + 4) + 2))) =
      10 * x.length + 5 * y.length + 16 := by omega
  rw [time] at exec
  change StackProgram.Exec typeKProgram typeKProgram.start _ _ _ at exec
  simpa only [x, y, typePrefix, List.cons_append, List.append_assoc] using exec

private abbrev SLeftControl := AnnotationControl ⊕ (AnnotationControl ⊕ (Bool ⊕
  (AnnotationControl ⊕ (Bool ⊕ Bool))))
private abbrev SRightControl := AnnotationControl ⊕ (AnnotationControl ⊕ (Bool ⊕
  (AnnotationControl ⊕ (AnnotationControl ⊕ (Bool ⊕ Bool)))))
private abbrev SControl := SRightControl ⊕ SLeftControl

private def sRight : StackProgram.Program 4 SRightControl :=
  StackProgram.seq (appendAnnotation 3 0 4) (StackProgram.seq (appendAnnotation 1 0 4)
    (StackProgram.seq (pushArrow 0) (StackProgram.seq (appendAnnotation 2 0 4)
      (StackProgram.seq (appendAnnotation 1 0 4) (StackProgram.seq (pushArrow 0) (pushArrow 0))))))

private def sLeft : StackProgram.Program 4 SLeftControl :=
  StackProgram.seq (appendAnnotation 3 0 4) (StackProgram.seq (appendAnnotation 2 0 4)
    (StackProgram.seq (pushArrow 0) (StackProgram.seq (appendAnnotation 1 0 4)
      (StackProgram.seq (pushArrow 0) (pushArrow 0)))))

/-- Prepare the instantiated S type from three complete annotations. Each
repeated annotation is physically copied, in reverse construction order. -/
def typeSProgram : StackProgram.Program 4 SControl :=
  StackProgram.seq sRight sLeft

def sSlots (stack a b c : List Bool) : StackMachine.Registers 4 :=
  fun r => if r = 0 then stack else if r = 1 then a else if r = 2 then b else if r = 3 then c else []

private theorem s_put (stack a b c word : List Bool) :
    StackMachine.set (sSlots stack a b c) 0 word = sSlots word a b c := by
  funext r
  fin_cases r <;> rfl

private theorem s_copy (slot : Fin 5) (fits : slot.val < 4) (nonzero : slot ≠ 0)
    (stack a b c : List Bool) :
    let r := sSlots stack a b c
    StackProgram.Exec (appendAnnotation slot 0 4) (.inl 0) r
      (5 * (r slot).length + 4) (true, sSlots (r slot ++ stack) a b c) := by
  dsimp only
  have distinct : slot ≠ (4 : Fin 5) := by
    intro eq
    subst slot
    omega
  have exec := appendAnnotation_exec slot 0 4 nonzero distinct (by decide) (sSlots stack a b c) rfl
  exact s_put stack a b c ((sSlots stack a b c) slot ++ stack) ▸ exec

private theorem s_push (stack a b c : List Bool) :
    StackProgram.Exec (pushArrow (k := 4) 0) false (sSlots stack a b c) 2
      (true, sSlots (true :: stack) a b c) := by
  exact s_put stack a b c (true :: stack) ▸ pushArrow_exec 0 (sSlots stack a b c)

/-- The S type uses three copies of its first annotation and two copies
of each of the other two. The exact time includes all six arrow tags. -/
theorem typeS_exec (a b c : TypedSK.Ty) (stack : List Bool) :
    StackProgram.Exec typeSProgram typeSProgram.start
      (sSlots stack (typePrefix a) (typePrefix b) (typePrefix c))
      (15 * (typePrefix a).length + 10 * ((typePrefix b).length + (typePrefix c).length) + 40)
      (true, sSlots (typePrefix (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) ++ stack)
        (typePrefix a) (typePrefix b) (typePrefix c)) := by
  let x := typePrefix a
  let y := typePrefix b
  let z := typePrefix c
  let argumentResult := true :: (x ++ (z ++ stack))
  let functionArgument := true :: (x ++ (y ++ argumentResult))
  let right := true :: functionArgument
  let leftResult := true :: (y ++ (z ++ right))
  let left := true :: (x ++ leftResult)
  have innerRight := StackProgram.exec_seq _ _ (s_copy 3 (by decide) (by decide) stack x y z)
    (StackProgram.exec_seq _ _ (s_copy 1 (by decide) (by decide) (z ++ stack) x y z)
      (StackProgram.exec_seq _ _ (s_push (x ++ (z ++ stack)) x y z)
        (StackProgram.exec_seq _ _ (s_copy 2 (by decide) (by decide) argumentResult x y z)
          (StackProgram.exec_seq _ _ (s_copy 1 (by decide) (by decide) (y ++ argumentResult) x y z)
            (StackProgram.exec_seq _ _ (s_push (x ++ (y ++ argumentResult)) x y z)
              (s_push functionArgument x y z))))))
  have rest := StackProgram.exec_seq _ _ (s_copy 3 (by decide) (by decide) right x y z)
    (StackProgram.exec_seq _ _ (s_copy 2 (by decide) (by decide) (z ++ right) x y z)
      (StackProgram.exec_seq _ _ (s_push (y ++ (z ++ right)) x y z)
        (StackProgram.exec_seq _ _ (s_copy 1 (by decide) (by decide) leftResult x y z)
          (StackProgram.exec_seq _ _ (s_push (x ++ leftResult) x y z)
            (s_push left x y z)))))
  have execution := StackProgram.exec_seq sRight sLeft innerRight rest
  let rightTime := (5 * z.length + 4) + ((5 * x.length + 4) +
    (2 + ((5 * y.length + 4) + ((5 * x.length + 4) + (2 + 2)))))
  let leftTime := (5 * z.length + 4) + ((5 * y.length + 4) + (2 + ((5 * x.length + 4) + (2 + 2))))
  change StackProgram.Exec typeSProgram typeSProgram.start (sSlots stack x y z)
    (rightTime + leftTime) (true, sSlots (true :: left) x y z) at execution
  have time : rightTime + leftTime = 15 * x.length + 10 * (y.length + z.length) + 40 := by
    dsimp only [leftTime, rightTime]
    omega
  rw [time] at execution
  simpa only [left, leftResult, right, functionArgument, argumentResult, x, y, z,
    typePrefix, List.cons_append, List.append_assoc] using execution

private abbrev ApplicationControl := Fin 12 ⊕ (Fin 4 ⊕ Fin 13)

private def splitArgumentSlot : Fin 3 → Fin 4 := ![0, 3, 2]
private def checkArgumentSlot : Fin 3 → Fin 4 := ![0, 1, 2]

/-- Apply the finite comparison to the two top words of a real concatenated
type stack. The first phase removes one complete argument from register 0. -/
def typeStackApply : StackProgram.Program 3 ApplicationControl :=
  StackProgram.seq (StackFrame.lift splitArgumentSlot typeSegmentProgram)
    (StackProgram.seq (StackWords.transfer 3 1)
      (StackFrame.lift checkArgumentSlot typeApplicationProgram))

private theorem split_argument_exec (arg : TypedSK.Ty) (stack : List Bool) :
    ∃ steps, steps ≤ prefixCost arg + 3 ∧
      StackProgram.Exec (StackFrame.lift splitArgumentSlot typeSegmentProgram) typeSegmentProgram.start
        (arrowSlots (typePrefix arg ++ stack) [] [] []) steps
        (true, arrowSlots stack [] [] (typePrefix arg).reverse) := by
  obtain ⟨steps, bound, verified⟩ := StackProgram.run_exists_exec _ _ _ _ _ (typeSegment_run arg stack [])
  have injective : Function.Injective splitArgumentSlot := by
    change ∀ x y : Fin 3, splitArgumentSlot x = splitArgumentSlot y → x = y
    decide +kernel
  have input : StackFrame.pull splitArgumentSlot (arrowSlots (typePrefix arg ++ stack) [] [] []) =
      segmentSlots (typePrefix arg ++ stack) [] [] := by
    funext r
    fin_cases r <;> rfl
  obtain ⟨out, executed, projection, retained⟩ := StackFrame.exec_lift splitArgumentSlot injective
    typeSegmentProgram verified _ input
  have at0 := congrFun projection (0 : Fin 3)
  have at3 := congrFun projection (1 : Fin 3)
  have at2 := congrFun projection (2 : Fin 3)
  have at1 := retained 1 (by intro r; fin_cases r <;> decide)
  change out 3 = (typePrefix arg).reverse ++ [] at at3
  rw [List.append_nil] at at3
  have exactOut : out = arrowSlots stack [] [] (typePrefix arg).reverse := by
    funext r
    fin_cases r
    · exact at0
    · exact at1
    · exact at2
    · exact at3
  exact ⟨steps, by omega, exactOut ▸ executed⟩

private theorem transferArgument (argument : TypedSK.Ty) (stack : List Bool) :
    StackProgram.Exec (StackWords.transfer 3 1) 0
      (arrowSlots stack [] [] (typePrefix argument).reverse)
      (2 * (typePrefix argument).length + 2)
      (true, arrowSlots stack (typePrefix argument) [] []) := by
  let middle := arrowSlots stack [] [] (typePrefix argument).reverse
  have put := StackWords.exec_transfer 3 1 (by decide) middle
  have out : StackMachine.set (StackMachine.set middle 3 []) 1 ((middle 3).reverse ++ middle 1) =
      arrowSlots stack (typePrefix argument) [] [] := by
    funext r
    fin_cases r <;> simp [middle, arrowSlots, StackMachine.set]
  rw [out] at put
  change StackProgram.Exec (StackWords.transfer 3 1) 0 middle
    (2 * ((typePrefix argument).reverse).length + 2)
    (true, arrowSlots stack (typePrefix argument) [] []) at put
  simpa only [List.length_reverse] using put

private theorem lifted_application (word argument : List Bool)
    (steps : Nat) (decision : Bool) (out : StackMachine.Registers 2)
    (exec : StackProgram.Exec typeApplicationProgram typeApplicationProgram.start
      (segmentSlots word argument []) steps (decision, out)) :
    StackProgram.Exec (StackFrame.lift checkArgumentSlot typeApplicationProgram)
      typeApplicationProgram.start (arrowSlots word argument [] []) steps
      (decision, arrowSlots (out 0) (out 1) (out 2) []) := by
  have injective : Function.Injective checkArgumentSlot := by
    change ∀ x y : Fin 3, checkArgumentSlot x = checkArgumentSlot y → x = y
    decide +kernel
  have input : StackFrame.pull checkArgumentSlot (arrowSlots word argument [] []) =
      segmentSlots word argument [] := by
    funext r
    fin_cases r <;> rfl
  obtain ⟨result, running, projection, retained⟩ := StackFrame.exec_lift checkArgumentSlot injective
    typeApplicationProgram exec _ input
  have at0 := congrFun projection (0 : Fin 3)
  have at1 := congrFun projection (1 : Fin 3)
  have at2 := congrFun projection (2 : Fin 3)
  have at3 := retained 3 (by intro r; fin_cases r <;> decide)
  have exactOut : result = arrowSlots (out 0) (out 1) (out 2) [] := by
    funext r
    fin_cases r
    · exact at0
    · exact at1
    · exact at2
    · exact at3
  exact exactOut ▸ running

/-- The application instruction consumes the top two types of the actual
stack. Success replaces them by the codomain and preserves every older bit.
An unequal domain produces a counted rejection. -/
theorem typeStackApply_arrow (argument domain codomain : TypedSK.Ty) (stack : List Bool) :
    ∃ steps out, steps ≤ prefixCost argument + prefixCost domain +
          2 * (typePrefix argument).length + 9 ∧
      StackProgram.Exec typeStackApply typeStackApply.start
        (arrowSlots (typePrefix argument ++ (typePrefix (.arr domain codomain) ++ stack)) [] [] [])
        steps (decide (domain = argument), out) ∧
      (domain = argument → out = arrowSlots (typePrefix codomain ++ stack) [] [] []) := by
  let fn := typePrefix (.arr domain codomain) ++ stack
  let arg := typePrefix argument
  obtain ⟨splitTime, splitBound, split⟩ := split_argument_exec argument fn
  have transfer := transferArgument argument fn
  let fuel := prefixCost domain + 4
  let result := StackProgram.run typeApplicationProgram fuel typeApplicationProgram.start
    (segmentSlots fn arg [])
  have compared : result.map Prod.fst = some (decide (domain = argument)) ∧
      (domain = argument → result = some (true, segmentSlots (typePrefix codomain ++ stack) [] [])) := by
    simpa only [result, fuel, fn, arg, List.append_nil] using
      typeApplication_arrow domain codomain argument stack []
  cases run : result with
  | none => simp [run] at compared
  | some answer =>
    obtain ⟨decision, registers⟩ := answer
    have decisionEq : decision = decide (domain = argument) := by
      simpa only [run, Option.map_some, Option.some.injEq] using compared.1
    obtain ⟨applyTime, bounded, applied⟩ := StackProgram.run_exists_exec _ _ _ _ _ run
    have comparedExec := lifted_application fn arg _ _ _ applied
    have linked := StackProgram.exec_seq _ _ split (StackProgram.exec_seq _ _ transfer comparedExec)
    change StackProgram.Exec typeStackApply typeStackApply.start _ _ _ at linked
    rw [decisionEq] at linked
    refine ⟨splitTime + (2 * (typePrefix argument).length + 2 + applyTime), _,
      by dsimp only [fuel] at bounded; omega, linked, ?_⟩
    intro same
    have observed := compared.2 same
    rw [run] at observed
    have output : registers = segmentSlots (typePrefix codomain ++ stack) [] [] :=
      congrArg Prod.snd (Option.some.inj observed)
    rw [output] <;> rfl

/-- An application whose function stack item is atomic reaches the literal
rejecting halt after reading the argument and the function head. -/
theorem typeStackApply_atom (argument : TypedSK.Ty) (name : Nat) (stack : List Bool) :
    ∃ steps out, steps ≤ prefixCost argument + 2 * (typePrefix argument).length + 7 ∧
      StackProgram.Exec typeStackApply typeStackApply.start
        (arrowSlots (typePrefix argument ++ (typePrefix (.atom name) ++ stack)) [] [] [])
        steps (false, out) := by
  let fn := typePrefix (.atom name) ++ stack
  obtain ⟨splitTime, splitBound, split⟩ := split_argument_exec argument fn
  have transfer := transferArgument argument fn
  let result := StackProgram.run typeApplicationProgram 2 typeApplicationProgram.start
    (segmentSlots fn (typePrefix argument) [])
  have observed : result.map Prod.fst = some false := typeApplication_atom name stack (typePrefix argument)
  cases run : result with
  | none => simp [run] at observed
  | some answer =>
    obtain ⟨decision, registers⟩ := answer
    have no : decision = false := by simpa only [run, Option.map_some, Option.some.injEq] using observed
    obtain ⟨count, enough, exec⟩ := StackProgram.run_exists_exec _ _ _ _ _ run
    have comparedExec := lifted_application fn (typePrefix argument) _ decision registers exec
    have linked := StackProgram.exec_seq _ _ split (StackProgram.exec_seq _ _ transfer comparedExec)
    change StackProgram.Exec typeStackApply typeStackApply.start _ _ _ at linked
    rw [no] at linked
    exact ⟨splitTime + (2 * (typePrefix argument).length + 2 + count), _, by omega, linked⟩

end D5.S0.Rewriting.TypedSKStackCompile
