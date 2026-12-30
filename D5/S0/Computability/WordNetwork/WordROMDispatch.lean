/- GID: D5/S0/Computability/WordNetwork/WordROMDispatch
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/WordROMDispatch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed object code checks and decodes one selected row of the original two-word ROM. -/

import D5.S0.Computability.WordNetwork.Tape
import D5.S0.Computability.WordNetwork.BiTagCodePrimitives
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Computability.WordNetwork.WordROMDispatch

open Turing.ToPartrec
open BiTagConcreteEvaln

private def emit (words : List Nat) : Code :=
  fields (words.map literal)

private theorem emit_eval (words v : List Nat) :
    (emit words).eval v = Part.some words := by
  have values : List.Forall₂ (fun code value => code.eval v = Part.some [value])
      (words.map literal) words := by
    induction words with
    | nil => exact .nil
    | cons n ns ih => exact .cons (evaluate_literal n v) ih
  simpa only [emit, List.append_nil] using
    (evaluate_fields values (show Code.nil.eval v = Part.some [] by simp [Code.nil_eval]))

private def compareLoop : Code :=
  let leftZero := .case (emit [0, 0]) (emit [0, 1])
  let decrement := .case (emit [0, 0]) (fields [literal 1, get 1, get 0])
  .case leftZero (.comp decrement (fields [get 1, get 0]))

private def less : Code := .fix compareLoop

private def comparison (regs : List Nat) : Part (List Nat ⊕ List Nat) :=
  (compareLoop.eval regs).map fun out =>
    if out.headI = 0 then .inl out.tail else .inr out.tail

private theorem compare_at_zero (y : Nat) :
    compareLoop.eval [0, y] = Part.some [0, if 0 < y then 1 else 0] := by
  unfold compareLoop
  rw [congrFun (Code.case_eval _ _) [0, y]]
  cases y with
  | zero => exact emit_eval _ _
  | succ y => exact emit_eval _ _

private theorem compare_step (x y : Nat) :
    compareLoop.eval [x + 1, y] =
      Part.some (match y with | 0 => [0, 0] | y + 1 => [1, x, y]) := by
  unfold compareLoop
  rw [congrFun (Code.case_eval _ _) [x + 1, y]]
  change (Code.comp (Code.case (emit [0, 0]) (fields [literal 1, get 1, get 0]))
    (fields [get 1, get 0])).eval [x, y] = _
  rw [eval_comp]
  have rev : (fields [get 1, get 0] Code.nil).eval [x, y] = Part.some ([y, x] ++ []) :=
    evaluate_fields (.cons (evaluate_get 1 _) (.cons (evaluate_get 0 _) .nil))
      (by simp [Code.nil_eval])
  rw [rev, Part.bind_some, List.append_nil]
  cases y with
  | zero =>
    rw [show (Code.case (emit [0, 0]) (fields [literal 1, get 1, get 0])).eval [0, x] =
        (emit [0, 0]).eval [x] from congrFun (Code.case_eval _ _) [0, x]]
    exact emit_eval _ _
  | succ y =>
    rw [show (Code.case (emit [0, 0]) (fields [literal 1, get 1, get 0])).eval [y + 1, x] =
        (fields [literal 1, get 1, get 0]).eval [y, x] from congrFun (Code.case_eval _ _) [y+1, x]]
    exact evaluate_fields (.cons (evaluate_literal 1 _) (.cons (evaluate_get 1 _)
      (.cons (evaluate_get 0 _) .nil))) (by simp [Code.nil_eval])

private theorem less_eval (x y : Nat) :
    less.eval [x, y] = Part.some [if x < y then 1 else 0] := by
  have loop (x y : Nat) :
      [if x < y then 1 else 0] ∈ PFun.fix comparison [x, y] := by
    induction x generalizing y with
    | zero =>
      apply PFun.mem_fix_iff.mpr
      left
      simp only [comparison, compare_at_zero, Part.map_some, List.headI_cons, ite_true, List.tail_cons]
      exact Part.mem_some _
    | succ x ih =>
      apply PFun.mem_fix_iff.mpr
      cases y with
      | zero =>
        left
        simp only [comparison, compare_step, Part.map_some, List.headI_cons, ite_true,
          List.tail_cons, Nat.not_lt_zero, ite_false]
        exact Part.mem_some _
      | succ y =>
        right
        refine ⟨[x, y], ?_, ?_⟩
        · simp only [comparison, compare_step, Part.map_some, List.headI_cons,
            Nat.one_ne_zero, ite_false, List.tail_cons]
          exact Part.mem_some _
        · simpa only [Nat.succ_lt_succ_iff] using ih y
  change (Code.fix compareLoop).eval [x, y] = _
  rw [congrFun (Code.fix_eval compareLoop) [x, y]]
  exact Part.eq_some_iff.mpr (loop x y)

private theorem compare_fields (regs : List Nat) (i j : Nat) :
    (call less [get i, get j]).eval regs =
      Part.some [if (regs.drop i).headI < (regs.drop j).headI then 1 else 0] := by
  have args := evaluate_fields (.cons (evaluate_get i regs) (.cons (evaluate_get j regs) .nil))
    (show Code.nil.eval regs = Part.some [] by simp [Code.nil_eval])
  simp only [call, eval_comp, args, List.append_nil, Part.bind_some, less_eval]

/-- A dispatch result distinguishes the original state/symbol faults, a
malformed instruction, the two halt decisions and the complete move. -/
def actionWords {states : Nat} : Option (Instruction states) → List Nat
  | none => [3]
  | some (.halt false) => [4]
  | some (.halt true) => [5]
  | some (.move symbol direction next) =>
    [6, next.val, symbol.val, match direction with | .stay => 0 | .left => 1 | .right => 2]

private def moveCode (symbol direction : Nat) : Code :=
  fields [literal 6, get 3, literal symbol, literal direction]

private def stopCode (result : Nat) : Code :=
  chooseZero (get 3) (emit [result]) (emit [3])
private def branchCode (tag : Nat) : Code :=
  if tag < 12 then
    chooseZero (call less [get 3, get 0]) (emit [3]) (moveCode (tag % 4) (tag / 4))
  else if tag = 12 then stopCode 4
  else if tag = 13 then stopCode 5
  else emit [3]

private def rowCode : Code :=
  .comp (select ((List.range 14).map branchCode) (.comp (emit [3]) Code.tail)) (.cons (get 4) Code.id)

private theorem select_eval (rows : List Code) (other : Code) (tag : Nat) (v : List Nat) :
    (select rows (.comp other Code.tail)).eval (tag :: v) = (rows[tag]?.getD other).eval v := by
  induction rows generalizing tag with
  | nil => simp [select, eval_comp, Code.tail_eval, Part.pure_eq_some]
  | cons row rows ih =>
    cases tag with
    | zero => exact congrFun (Code.case_eval row (select rows (.comp other Code.tail))) (0 :: v)
    | succ tag =>
      have equals := congrFun (Code.case_eval row (select rows (.comp other Code.tail))) (tag.succ :: v)
      exact equals.trans (ih tag)

private theorem choose_eval (test whenZero whenPositive : Code) (v : List Nat)
    (n : Nat) (evaluated : test.eval v = Part.some [n]) :
    (chooseZero test whenZero whenPositive).eval v =
      if n = 0 then whenZero.eval v else whenPositive.eval v := by
  cases n with
  | zero => simpa only [ite_true] using choose_zero_result evaluated
  | succ n => simpa only [Nat.succ_ne_zero, ite_false] using choose_succ_result evaluated

private theorem move_code_eval (states state scanned next tag symbol direction : Nat) :
    (moveCode symbol direction).eval [states, state, scanned, next, tag] =
      Part.some [6, next, symbol, direction] := by
  change (fields [literal 6, get 3, literal symbol, literal direction] Code.nil).eval
    [states, state, scanned, next, tag] = Part.some ([6, next, symbol, direction] ++ [])
  exact evaluate_fields (.cons (evaluate_literal 6 _) (.cons (evaluate_get 3 _)
    (.cons (evaluate_literal symbol _) (.cons (evaluate_literal direction _) .nil))))
    (by simp [Code.nil_eval])

private theorem stop_code_eval (states state scanned next tag result : Nat) :
    (stopCode result).eval [states, state, scanned, next, tag] =
      Part.some (if next = 0 then [result] else [3]) := by
  unfold stopCode
  rw [choose_eval _ _ _ _ next (evaluate_get 3 _)]
  split <;> apply emit_eval

private theorem row_eval (states state scanned : Nat) (next tag : Word) :
    rowCode.eval [states, state, scanned, next.val, tag.val] =
      Part.some (actionWords (Instruction.ofWords (states := states) (next, tag))) := by
  let v := [states, state, scanned, next.val, tag.val]
  have init : (Code.cons (get 4) Code.id).eval v = Part.some (tag.val :: v) := by
    simp only [eval_cons, evaluate_get, v, List.drop_succ_cons, List.drop_zero, List.headI_cons,
      Code.id_eval, Part.pure_eq_some, Part.bind_some]
  have selected :
      (((List.range 14).map branchCode)[tag.val]?.getD (emit [3])).eval v =
        (branchCode tag.val).eval v := by
    by_cases fit : tag.val < 14
    · simp only [List.getElem?_map, List.getElem?_range fit, Option.map_some,
        Option.getD_some]
    · simp only [List.getElem?_map, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt fit : (List.range 14).length ≤ tag.val), Option.map_none,
        Option.getD_none]
      have outMoves : ¬ tag.val < 12 := by omega
      have outFalse : tag.val ≠ 12 := by omega
      have outTrue : tag.val ≠ 13 := by omega
      simp [branchCode, outMoves, outFalse, outTrue]
  change rowCode.eval v = _
  rw [rowCode, eval_comp, init, Part.bind_some, select_eval, selected]
  by_cases move : tag.val < 12
  · have ordered : (call less [get 3, get 0]).eval v =
        Part.some [if next.val < states then 1 else 0] := compare_fields v 3 0
    rw [branchCode, ite_eq_left move]
    by_cases legal : next.val < states
    · rw [choose_eval _ _ _ _ 1 (by simpa only [ite_eq_left legal] using ordered)]
      simp only [Nat.one_ne_zero, ite_false]
      rw [move_code_eval]
      simp only [Instruction.ofWords, dite_eq_left move, dite_eq_left legal, actionWords]
      by_cases stay : tag.val < 4
      · simp only [ite_eq_left stay]
        have zero : tag.val / 4 = 0 := by omega
        simp [zero]
      · by_cases left : tag.val < 8
        · simp only [ite_eq_right stay, ite_eq_left left]
          have one : tag.val / 4 = 1 := by omega
          simp [one]
        · simp only [ite_eq_right stay, ite_eq_right left]
          have two : tag.val / 4 = 2 := by omega
          simp [two]
    · rw [choose_eval _ _ _ _ 0 (by simpa only [ite_eq_right legal] using ordered)]
      simp only [ite_true, Instruction.ofWords, dite_eq_left move, dite_eq_right legal, actionWords]
      exact emit_eval _ _
  · rw [branchCode, ite_eq_right move]
    by_cases reject : tag.val = 12
    · rw [ite_eq_left reject, stop_code_eval]
      simp only [Instruction.ofWords, reject, ite_true]
      split <;> rfl
    · rw [ite_eq_right reject]
      by_cases accept : tag.val = 13
      · rw [ite_eq_left accept, stop_code_eval]
        simp only [Instruction.ofWords, dite_eq_right move, ite_eq_right reject, ite_eq_left accept]
        split <;> rfl
      · simp only [ite_eq_right accept, Instruction.ofWords, dite_eq_right move, ite_eq_right reject]
        split <;> exact emit_eval _ _


/-- Input is `[states, state, scanned, rowNext, rowTag]`. The original
state check runs before the symbol check, and both run before decoding. -/
def dispatch : Code :=
  chooseZero (call less [get 1, get 0]) (emit [1])
    (chooseZero (call less [get 2, literal 4]) (emit [2]) rowCode)

/-- The fixed source dispatch has the original fault order and row semantics. -/
theorem dispatch_eval (states : Nat) (state scanned next tag : Word) :
    dispatch.eval [states, state.val, scanned.val, next.val, tag.val] =
      Part.some (if state.val < states then
        if scanned.val < 4 then actionWords (Instruction.ofWords (states := states) (next, tag))
        else [2]
      else [1]) := by
  let v := [states, state.val, scanned.val, next.val, tag.val]
  have legalState : (call less [get 1, get 0]).eval v =
      Part.some [if state.val < states then 1 else 0] := compare_fields v 1 0
  have legalSymbol : (call less [get 2, literal 4]).eval v =
      Part.some [if scanned.val < 4 then 1 else 0] := by
    have args := evaluate_fields (.cons (evaluate_get 2 v) (.cons (evaluate_literal 4 v) .nil))
      (show Code.nil.eval v = Part.some [] by simp [Code.nil_eval])
    rw [call, eval_comp, args, Part.bind_some]
    exact less_eval scanned.val 4
  change dispatch.eval v = _
  unfold dispatch
  by_cases stateOK : state.val < states
  · rw [choose_eval _ _ _ _ 1 (by simpa only [ite_eq_left stateOK] using legalState)]
    simp only [Nat.one_ne_zero, ite_false, ite_eq_left stateOK]
    by_cases symbolOK : scanned.val < 4
    · rw [choose_eval _ _ _ _ 1 (by simpa only [ite_eq_left symbolOK] using legalSymbol)]
      simpa only [Nat.one_ne_zero, ite_false, ite_eq_left symbolOK] using
        row_eval states state.val scanned.val next tag
    · rw [choose_eval _ _ _ _ 0 (by simpa only [ite_eq_right symbolOK] using legalSymbol)]
      simp only [ite_true, ite_eq_right symbolOK]
      exact emit_eval _ _
  · rw [choose_eval _ _ _ _ 0 (by simpa only [ite_eq_right stateOK] using legalState)]
    simp only [ite_true, ite_eq_right stateOK]
    exact emit_eval _ _

end D5.S0.Computability.WordNetwork.WordROMDispatch
