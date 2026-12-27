/- GID: D5/S0/Computability/WordNetwork/BiTagCodePrimitives
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.TuringMachine.ToPartrec]
   utility: none
   digest: List-code operations and their exact partial evaluation equations. -/

import Mathlib.Computability.TuringMachine.ToPartrec

/-! The list-code primitives used by the concrete numerical interpreter. -/

namespace D5.S0.Computability.WordNetwork.BiTagConcreteEvaln

open Turing.ToPartrec

def dropCode : Nat → Code
  | 0 => Code.id
  | n + 1 => .comp (dropCode n) Code.tail

def get (i : Nat) : Code := .comp Code.head (dropCode i)

def literal : Nat → Code
  | 0 => Code.zero
  | n + 1 => .comp Code.succ (literal n)

def fields (items : List Code) (suffix : Code := Code.nil) : Code :=
  items.foldr Code.cons suffix

def call (code : Code) (args : List Code) : Code := .comp code (fields args)

def succOf (c : Code) : Code := .comp Code.succ c
def predOf (c : Code) : Code := .comp Code.pred c

def chooseZero (test whenZero whenPositive : Code) : Code :=
  .comp (.case whenZero (.comp whenPositive Code.tail)) (.cons test Code.id)

def select : List Code → Code → Code
  | [], other => other
  | code :: rest, other => .case code (select rest other)

-- Explicitly applying the evaluation equations avoids asking the rewriter
-- to infer the function type of a partially applied PFun.
theorem eval_comp (f g : Code) (v : List Nat) :
    (Code.comp f g).eval v = (g.eval v).bind (fun x : List Nat => f.eval x) :=
  congrFun (Code.comp_eval f g) v

theorem eval_cons (f g : Code) (v : List Nat) :
    (Code.cons f g).eval v =
      (f.eval v).bind (fun x : List Nat =>
        (g.eval v).bind (fun xs : List Nat => Part.some (x.headI :: xs))) :=
  congrFun (Code.cons_eval f g) v

theorem evaluate_drop (i : Nat) (v : List Nat) :
    (dropCode i).eval v = Part.some (v.drop i) := by
  induction i generalizing v with
  | zero => simp only [dropCode, Code.id_eval, Part.pure_eq_some, List.drop_zero]
  | succ i ih =>
    simp only [dropCode, eval_comp, Code.tail_eval, Part.pure_eq_some, Part.bind_some, ih] <;>
      cases v <;> simp

theorem evaluate_get (i : Nat) (v : List Nat) :
    (get i).eval v = Part.some [(v.drop i).headI] := by
  simp only [get, eval_comp, evaluate_drop, Part.bind_some, Code.head_eval, Part.pure_eq_some]

theorem evaluate_literal (n : Nat) (v : List Nat) :
    (literal n).eval v = Part.some [n] := by
  induction n with
  | zero => simp only [literal, Code.zero_eval, Part.pure_eq_some]
  | succ n ih =>
    simp only [literal, eval_comp, ih, Part.bind_some, Code.succ_eval,
      Part.pure_eq_some, List.headI_cons]

theorem evaluate_fields {items : List Code} {values : List Nat}
    {suffix : Code} {v rest : List Nat}
    (evaluated : List.Forall₂ (fun code value => code.eval v = Part.some [value]) items values)
    (suffix_eval : suffix.eval v = Part.some rest) :
    (fields items suffix).eval v = Part.some (values ++ rest) := by
  induction evaluated with
  | nil => exact suffix_eval
  | cons value _ ih =>
    unfold fields at ih ⊢
    simp only [List.foldr_cons, eval_cons, value, ih, Part.bind_some,
      List.headI_cons, List.cons_append]

theorem choose_zero_result {test yes no : Code} {v : List Nat}
    (h : test.eval v = Part.some [0]) :
    (chooseZero test yes no).eval v = yes.eval v := by
  simp only [chooseZero, eval_comp, eval_cons, h, Code.id_eval,
    Part.pure_eq_some, Part.bind_some, List.headI_cons]
  exact congrFun (Code.case_eval yes (Code.comp no Code.tail)) (0 :: v)

theorem choose_succ_result {test yes no : Code} {v : List Nat} {n : Nat}
    (h : test.eval v = Part.some [n + 1]) :
    (chooseZero test yes no).eval v = no.eval v := by
  simp only [chooseZero, eval_comp, eval_cons, h, Code.id_eval,
    Part.pure_eq_some, Part.bind_some, List.headI_cons]
  calc
    _ = (Code.comp no Code.tail).eval (n :: v) :=
      congrFun (Code.case_eval yes (Code.comp no Code.tail)) ((n + 1) :: v)
    _ = _ := by
      simp only [eval_comp, Code.tail_eval, Part.pure_eq_some, Part.bind_some, List.tail_cons]

theorem evaluate_prec_zero (f g : Code) (v : List Nat) (value : Nat)
    (h : f.eval v = Part.some [value]) :
    (Code.prec f g).eval (0 :: v) = Part.some [value] := by
  simp only [Code.prec, eval_comp, eval_cons, Code.head_eval, Code.tail_eval, Code.nil_eval,
    Code.case_eval, Code.id_eval, Part.pure_eq_some, Part.bind_some, List.headI_cons,
    List.tail_cons, h]
  change (Part.some (value :: v)).bind (fun xs : List Nat => Part.some [xs.headI]) = _
  rw [Part.bind_some, List.headI_cons]

end D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
