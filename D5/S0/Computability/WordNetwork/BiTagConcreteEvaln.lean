/- GID: D5/S0/Computability/WordNetwork/BiTagConcreteEvaln
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.PartrecCode]
   utility: none
   digest: A concrete list program evaluates bounded numerical codes using an explicit return stack. -/

import D5.S0.Computability.WordNetwork.BiTagBoundedProbe

/-! Object code for the numerical bounded evaluator. Its return stack is
part of the interpreted list, with a fixed-width frame for each pending call. -/

namespace D5.S0.Computability.WordNetwork.BiTagConcreteEvaln

open Turing.ToPartrec

private def dropCode : Nat → Code
  | 0 => Code.id
  | n + 1 => .comp (dropCode n) Code.tail

private def get (i : Nat) : Code := .comp Code.head (dropCode i)

private def literal : Nat → Code
  | 0 => Code.zero
  | n + 1 => .comp Code.succ (literal n)

private def fields (items : List Code) (suffix : Code := Code.nil) : Code :=
  items.foldr Code.cons suffix

private def call (code : Code) (args : List Code) : Code := .comp code (fields args)

private def succOf (c : Code) : Code := .comp Code.succ c
private def predOf (c : Code) : Code := .comp Code.pred c

private def chooseZero (test whenZero whenPositive : Code) : Code :=
  .comp (.case whenZero (.comp whenPositive Code.tail)) (.cons test Code.id)

private def select : List Code → Code → Code
  | [], other => other
  | code :: rest, other => .case code (select rest other)

-- Explicitly applying the evaluation equations avoids asking the rewriter
-- to infer the function type of a partially applied PFun.
private theorem eval_comp (f g : Code) (v : List Nat) :
    (Code.comp f g).eval v = (g.eval v).bind (fun x : List Nat => f.eval x) :=
  congrFun (Code.comp_eval f g) v

private theorem eval_cons (f g : Code) (v : List Nat) :
    (Code.cons f g).eval v =
      (f.eval v).bind (fun x : List Nat =>
        (g.eval v).bind (fun xs : List Nat => Part.some (x.headI :: xs))) :=
  congrFun (Code.cons_eval f g) v

private theorem evaluate_drop (i : Nat) (v : List Nat) :
    (dropCode i).eval v = Part.some (v.drop i) := by
  induction i generalizing v with
  | zero => simp only [dropCode, Code.id_eval, Part.pure_eq_some, List.drop_zero]
  | succ i ih =>
    simp only [dropCode, eval_comp, Code.tail_eval, Part.pure_eq_some, Part.bind_some, ih] <;>
      cases v <;> simp

private theorem evaluate_get (i : Nat) (v : List Nat) :
    (get i).eval v = Part.some [(v.drop i).headI] := by
  simp only [get, eval_comp, evaluate_drop, Part.bind_some, Code.head_eval, Part.pure_eq_some]

private theorem evaluate_literal (n : Nat) (v : List Nat) :
    (literal n).eval v = Part.some [n] := by
  induction n with
  | zero => simp only [literal, Code.zero_eval, Part.pure_eq_some]
  | succ n ih =>
    simp only [literal, eval_comp, ih, Part.bind_some, Code.succ_eval,
      Part.pure_eq_some, List.headI_cons]

private theorem evaluate_fields {items : List Code} {values : List Nat}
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

private theorem choose_zero_result {test yes no : Code} {v : List Nat}
    (h : test.eval v = Part.some [0]) :
    (chooseZero test yes no).eval v = yes.eval v := by
  simp only [chooseZero, eval_comp, eval_cons, h, Code.id_eval,
    Part.pure_eq_some, Part.bind_some, List.headI_cons]
  exact congrFun (Code.case_eval yes (Code.comp no Code.tail)) (0 :: v)

private theorem choose_succ_result {test yes no : Code} {v : List Nat} {n : Nat}
    (h : test.eval v = Part.some [n + 1]) :
    (chooseZero test yes no).eval v = no.eval v := by
  simp only [chooseZero, eval_comp, eval_cons, h, Code.id_eval,
    Part.pure_eq_some, Part.bind_some, List.headI_cons]
  calc
    _ = (Code.comp no Code.tail).eval (n :: v) :=
      congrFun (Code.case_eval yes (Code.comp no Code.tail)) ((n + 1) :: v)
    _ = _ := by
      simp only [eval_comp, Code.tail_eval, Part.pure_eq_some, Part.bind_some, List.tail_cons]

private theorem evaluate_prec_zero (f g : Code) (v : List Nat) (value : Nat)
    (h : f.eval v = Part.some [value]) :
    (Code.prec f g).eval (0 :: v) = Part.some [value] := by
  simp only [Code.prec, eval_comp, eval_cons, Code.head_eval, Code.tail_eval, Code.nil_eval,
    Code.case_eval, Code.id_eval, Part.pure_eq_some, Part.bind_some, List.headI_cons,
    List.tail_cons, h]
  change (Part.some (value :: v)).bind (fun xs : List Nat => Part.some [xs.headI]) = _
  rw [Part.bind_some, List.headI_cons]

private theorem evaluate_prec (base body : Code) (v : List Nat) (accumulator : Nat → Nat)
    (initial : base.eval v = Part.some [accumulator 0])
    (advance : ∀ i, body.eval (i :: accumulator i :: v) = Part.some [accumulator (i + 1)])
    (count : Nat) : (Code.prec base body).eval (count :: v) = Part.some [accumulator count] := by
  cases count with
  | zero => exact evaluate_prec_zero base body v (accumulator 0) initial
  | succ n =>
    let advanceRegisters (registers : List Nat) : Part (List Nat ⊕ List Nat) :=
      (body.eval (registers.headI :: registers.tail.tail)).bind fun x =>
        let next := registers.headI.succ :: registers.tail.headI.pred :: x.headI ::
          registers.tail.tail.tail
        Part.some (if registers.tail.headI = 0 then Sum.inl next else Sum.inr next)
    have progress (i left : Nat) (span : i + left = n) :
        (n.succ :: 0 :: accumulator n.succ :: v) ∈
          PFun.fix advanceRegisters (i :: left :: accumulator i :: v) := by
      induction left generalizing i with
      | zero =>
        have hi : i = n := by omega
        subst i
        apply PFun.mem_fix_iff.mpr
        left
        simpa only [advanceRegisters, List.headI_cons, List.tail_cons, advance,
          Part.bind_some, Nat.pred_zero, ite_eq_left (show (0 : Nat) = 0 from rfl), ite_true] using
          (Part.mem_some (Sum.inl (n.succ :: 0 :: accumulator n.succ :: v) :
            List Nat ⊕ List Nat))
      | succ left ih =>
        have next : i + 1 + left = n := by omega
        apply PFun.mem_fix_iff.mpr
        right
        refine ⟨(i + 1) :: left :: accumulator (i + 1) :: v, ?_, ih (i + 1) next⟩
        simpa only [advanceRegisters, List.headI_cons, List.tail_cons, advance, Part.bind_some,
          Nat.pred_succ, Nat.succ_ne_zero, ite_false] using
          (Part.mem_some (Sum.inr ((i + 1) :: left :: accumulator (i + 1) :: v) :
            List Nat ⊕ List Nat))
    have fixed := Part.eq_some_iff.mpr (progress 0 n (Nat.zero_add n))
    simp [Code.prec, Part.bind_assoc, Bind.bind]
    change ((Part.some v).bind (fun input : List Nat => base.eval input)).bind
      (fun result : List Nat => _) = _
    rw [Part.bind_some, initial, Part.bind_some]
    simp only [List.headI_cons]
    let rawStep (registers : List Nat) : Part (List Nat ⊕ List Nat) :=
      ((Part.some registers.tail).bind (fun input : List Nat => Code.pred.eval input)).bind fun y =>
        ((Part.some (registers.headI :: registers.tail.tail)).bind
          (fun input : List Nat => body.eval input)).bind fun x =>
          let next := registers.headI.succ :: y.headI :: x.headI :: registers.tail.tail.tail
          Part.some (if registers.tail.headI = 0 then Sum.inl next else Sum.inr next)
    have normalizeStep : rawStep = advanceRegisters := by
      funext registers
      simp only [rawStep, advanceRegisters, Part.bind_some, Code.pred_eval,
        Part.pure_eq_some, List.headI_cons]
    change (PFun.fix rawStep (0 :: n :: accumulator 0 :: v)).bind
      (fun xs : List Nat => Part.some [xs.tail.tail.headI]) = _
    rw [normalizeStep]
    change (PFun.fix advanceRegisters (0 :: n :: accumulator 0 :: v)).bind
      (fun xs : List Nat => Part.some [xs.tail.tail.headI]) = Part.some [accumulator n.succ]
    simp only [fixed, Part.bind_some, List.tail_cons, List.headI_cons]

-- Arithmetic inputs are [count, value]. The recursion body sees
-- [index, accumulator, value].
private def addCode : Code := Code.prec Code.head (succOf (get 1))
private def subtractCode : Code := Code.prec Code.head (predOf (get 1))
private def multiplyCode : Code := Code.prec Code.zero (call addCode [get 1, get 2])

private def add (a b : Code) : Code := call addCode [a, b]
private def subtract (a b : Code) : Code := call subtractCode [b, a]
private def multiply (a b : Code) : Code := call multiplyCode [a, b]
private def square (a : Code) : Code := multiply a a

private theorem evaluate_add_code (count value : Nat) :
    addCode.eval [count, value] = Part.some [count + value] := by
  refine evaluate_prec Code.head (succOf (get 1)) [value] (fun i => i + value) ?_ ?_ count
  · simp only [Code.head_eval, Part.pure_eq_some, List.headI_cons, Nat.zero_add]
  · intro i
    simp only [succOf, eval_comp, evaluate_get, List.drop_succ_cons, List.drop_zero,
      List.headI_cons, Part.bind_some, Code.succ_eval, Part.pure_eq_some]
    rw [show (i + value).succ = i + 1 + value by omega]

private theorem evaluate_subtract_code (count value : Nat) :
    subtractCode.eval [count, value] = Part.some [value - count] := by
  refine evaluate_prec Code.head (predOf (get 1)) [value] (fun i => value - i) ?_ ?_ count
  · simp only [Code.head_eval, Part.pure_eq_some, List.headI_cons, Nat.sub_zero]
  · intro i
    simp only [predOf, eval_comp, evaluate_get, List.drop_succ_cons, List.drop_zero,
      List.headI_cons, Part.bind_some, Code.pred_eval, Part.pure_eq_some]
    rw [Nat.pred_eq_sub_one, Nat.sub_sub]

private theorem evaluate_call (body : Code) {args : List Code} {v values : List Nat}
    (args_run : List.Forall₂ (fun code value => code.eval v = Part.some [value]) args values) :
    (call body args).eval v = body.eval values := by
  have run := evaluate_fields args_run (suffix := Code.nil) (rest := []) (by
    simp only [Code.nil_eval, Part.pure_eq_some])
  rw [List.append_nil] at run
  simp only [call, eval_comp, run, Part.bind_some]

private theorem evaluate_multiply_code (count value : Nat) :
    multiplyCode.eval [count, value] = Part.some [count * value] := by
  refine evaluate_prec Code.zero (call addCode [get 1, get 2]) [value] (fun i => i * value) ?_ ?_ count
  · simp only [Code.zero_eval, Part.pure_eq_some, Nat.zero_mul]
  · intro i
    have one : (get 1).eval [i, i * value, value] = Part.some [i * value] := evaluate_get _ _
    have two : (get 2).eval [i, i * value, value] = Part.some [value] := evaluate_get _ _
    rw [evaluate_call addCode (.cons one (.cons two .nil)), evaluate_add_code, Nat.succ_mul]

private theorem evaluate_add {a b : Code} {v : List Nat} {x y : Nat}
    (ha : a.eval v = Part.some [x]) (hb : b.eval v = Part.some [y]) :
    (add a b).eval v = Part.some [x + y] := by
  rw [add, evaluate_call addCode (.cons ha (.cons hb .nil)), evaluate_add_code]

private theorem evaluate_subtract {a b : Code} {v : List Nat} {x y : Nat}
    (ha : a.eval v = Part.some [x]) (hb : b.eval v = Part.some [y]) :
    (subtract a b).eval v = Part.some [x - y] := by
  rw [subtract, evaluate_call subtractCode (.cons hb (.cons ha .nil)), evaluate_subtract_code]

private theorem evaluate_multiply {a b : Code} {v : List Nat} {x y : Nat}
    (ha : a.eval v = Part.some [x]) (hb : b.eval v = Part.some [y]) :
    (multiply a b).eval v = Part.some [x * y] := by
  rw [multiply, evaluate_call multiplyCode (.cons ha (.cons hb .nil)), evaluate_multiply_code]

-- The search predicate receives [candidate, input]. A positive difference
-- means the next square exceeds the argument.
private def sqrtCode : Code :=
  Code.rfind (chooseZero (subtract (square (succOf (get 0))) (get 1))
    (literal 1) (literal 0))

private def divFour : Code :=
  Code.rfind (chooseZero (subtract (multiply (literal 4) (succOf (get 0))) (get 1))
    (literal 1) (literal 0))

private def remFour : Code :=
  subtract (get 0) (multiply (literal 4) (call divFour [get 0]))

private def pairCode : Code :=
  chooseZero (subtract (get 1) (get 0))
    (add (add (square (get 0)) (get 0)) (get 1))
    (add (square (get 1)) (get 0))

private def unpairCode : Code :=
  let rem := subtract (get 1) (square (get 0))
  let split := chooseZero (subtract (get 0) rem)
    (fields [get 0, subtract rem (get 0)])
    (fields [rem, get 0])
  .comp split (fields [call sqrtCode [get 0], get 0])

private def pair (a b : Code) : Code := call pairCode [a, b]

private def withUnpair (i : Nat) (body : Code) : Code :=
  let xy := call unpairCode [get i]
  .comp body (fields [.comp (get 0) xy, .comp (get 1) xy] Code.id)

private theorem evaluate_rfind (test : Code) (v : List Nat) (last : Nat)
    (atLast : test.eval (last :: v) = Part.some [0])
    (before : ∀ i < last, test.eval (i :: v) = Part.some [1]) :
    (Code.rfind test).eval v = Part.some [last] := by
  let search (regs : List Nat) : Part (List Nat ⊕ List Nat) :=
    (test.eval regs).bind fun y =>
      Part.some (if y.headI = 0 then .inl (regs.headI.succ :: regs.tail)
        else .inr (regs.headI.succ :: regs.tail))
  have reach (left i : Nat) (span : i + left = last) :
      last.succ :: v ∈ PFun.fix search (i :: v) := by
    induction left generalizing i with
    | zero =>
      have eq : i = last := by omega
      subst i
      apply PFun.mem_fix_iff.mpr
      left
      simpa [search, atLast, Part.bind_some] using
        (Part.mem_some (Sum.inl (last.succ :: v) : List Nat ⊕ List Nat))
    | succ left ih =>
      have earlier : i < last := by omega
      have next : i + 1 + left = last := by omega
      apply PFun.mem_fix_iff.mpr
      right
      refine ⟨(i + 1) :: v, ?_, ih (i + 1) next⟩
      simpa [search, before i earlier, Part.bind_some] using
        (Part.mem_some (Sum.inr ((i + 1) :: v) : List Nat ⊕ List Nat))
  have finished := Part.eq_some_iff.mpr (reach last 0 (Nat.zero_add last))
  have fixed : (Code.fix (Code.cons test (Code.cons Code.succ Code.tail))).eval (0 :: v) =
      PFun.fix search (0 :: v) := by
    rw [Code.fix_eval]
    apply congrArg (fun f : List Nat →. List Nat ⊕ List Nat => PFun.fix f (0 :: v))
    funext regs
    simp [search, eval_cons, Code.succ_eval, Code.tail_eval, Part.map_eq_map, Part.bind_eq_bind,
      Part.map_bind, Part.pure_eq_some, Part.bind_some, Part.map_some, List.headI_cons,
      List.tail_cons] <;> rfl
  simp only [Code.rfind, eval_comp, Code.zero'_eval, Part.pure_eq_some, Part.bind_some,
    fixed, finished, Code.pred_eval, List.headI_cons, Nat.pred_succ]

private theorem evaluate_threshold (value cutoff : Nat) (measure : Code) (bound : Nat → Nat)
    (evaluated : ∀ i, measure.eval [i, value] = Part.some [bound i])
    (below : value < bound cutoff)
    (before : ∀ i < cutoff, bound i ≤ value) :
    (Code.rfind (chooseZero (subtract measure (get 1)) (literal 1) (literal 0))).eval
      [value] = Part.some [cutoff] := by
  have guard (i : Nat) : (subtract measure (get 1)).eval [i, value] =
      Part.some [bound i - value] :=
    evaluate_subtract (evaluated i) (evaluate_get 1 _)
  refine evaluate_rfind _ [value] cutoff ?_ ?_
  · have diff : bound cutoff - value = (bound cutoff - value - 1) + 1 := by omega
    rw [choose_succ_result ((guard cutoff).trans (congrArg (fun n => Part.some [n]) diff))]
    exact evaluate_literal 0 _
  · intro i hi
    have diff : bound i - value = 0 := Nat.sub_eq_zero_of_le (before i hi)
    rw [choose_zero_result ((guard i).trans (congrArg (fun n => Part.some [n]) diff))]
    exact evaluate_literal 1 _

private theorem evaluate_successor {c : Code} {v : List Nat} {x : Nat}
    (h : c.eval v = Part.some [x]) : (succOf c).eval v = Part.some [x + 1] := by
  simp only [succOf, eval_comp, h, Part.bind_some, Code.succ_eval,
    Part.pure_eq_some, List.headI_cons]

private theorem evaluate_square {c : Code} {v : List Nat} {x : Nat}
    (h : c.eval v = Part.some [x]) : (square c).eval v = Part.some [x * x] :=
  evaluate_multiply h h

private theorem evaluate_div_four (value : Nat) :
    divFour.eval [value] = Part.some [value / 4] := by
  refine evaluate_threshold value (value / 4) (multiply (literal 4) (succOf (get 0)))
    (fun i => 4 * (i + 1)) ?_ (by omega) (by omega)
  intro i
  exact evaluate_multiply (evaluate_literal 4 _) (evaluate_successor (evaluate_get 0 _))

private theorem evaluate_rem_four (value : Nat) :
    remFour.eval [value] = Part.some [value % 4] := by
  have input : (get 0).eval [value] = Part.some [value] := evaluate_get 0 [value]
  have quotient : (call divFour [get 0]).eval [value] = Part.some [value / 4] := by
    exact (evaluate_call divFour (.cons input .nil)).trans (evaluate_div_four value)
  have product : (multiply (literal 4) (call divFour [get 0])).eval [value] =
      Part.some [4 * (value / 4)] := evaluate_multiply (evaluate_literal 4 _) quotient
  have equation : value - 4 * (value / 4) = value % 4 := by omega
  simpa only [remFour, equation] using evaluate_subtract input product

private theorem evaluate_sqrt (value : Nat) :
    sqrtCode.eval [value] = Part.some [Nat.sqrt value] := by
  refine evaluate_threshold value (Nat.sqrt value) (square (succOf (get 0)))
    (fun i => (i + 1) * (i + 1)) ?_ (Nat.lt_succ_sqrt value) ?_
  · intro i
    exact evaluate_square (evaluate_successor (evaluate_get 0 _))
  · intro i hi
    exact Nat.le_sqrt.mp (Nat.succ_le_of_lt hi)

private theorem evaluate_pair_code (x y : Nat) :
    pairCode.eval [x, y] = Part.some [Nat.pair x y] := by
  have first : (get 0).eval [x, y] = Part.some [x] := evaluate_get _ _
  have second : (get 1).eval [x, y] = Part.some [y] := evaluate_get _ _
  have guard := evaluate_subtract second first
  unfold pairCode Nat.pair
  by_cases less : x < y
  · have diff : y - x = (y - x - 1) + 1 := by omega
    rw [choose_succ_result (guard.trans (congrArg (fun n => Part.some [n]) diff)), if_pos less]
    exact evaluate_add (evaluate_square second) first
  · rw [choose_zero_result (guard.trans (congrArg (fun n => Part.some [n])
        (Nat.sub_eq_zero_of_le (Nat.le_of_not_gt less)))), if_neg less]
    exact evaluate_add (evaluate_add (evaluate_square first) first) second

private theorem evaluate_pair {a b : Code} {v : List Nat} {x y : Nat}
    (ha : a.eval v = Part.some [x]) (hb : b.eval v = Part.some [y]) :
    (pair a b).eval v = Part.some [Nat.pair x y] := by
  rw [pair, evaluate_call pairCode (.cons ha (.cons hb .nil)), evaluate_pair_code]

private theorem evaluate_unpair_code (value : Nat) :
    unpairCode.eval [value] = Part.some [(Nat.unpair value).1, (Nat.unpair value).2] := by
  let root := Nat.sqrt value
  let remainder := value - root * root
  have getValue : (get 0).eval [value] = Part.some [value] := evaluate_get 0 [value]
  have sqrtValue : (call sqrtCode [get 0]).eval [value] = Part.some [root] := by
    exact (evaluate_call sqrtCode (.cons getValue .nil)).trans (evaluate_sqrt value)
  have input : (fields [call sqrtCode [get 0], get 0]).eval [value] =
      Part.some [root, value] :=
    evaluate_fields (.cons sqrtValue (.cons (evaluate_get 0 _) .nil))
      (by simp only [Code.nil_eval, Part.pure_eq_some])
  have first : (get 0).eval [root, value] = Part.some [root] := evaluate_get _ _
  have second : (get 1).eval [root, value] = Part.some [value] := evaluate_get _ _
  have rem : (subtract (get 1) (square (get 0))).eval [root, value] =
      Part.some [remainder] := evaluate_subtract second (evaluate_square first)
  have guard := evaluate_subtract first rem
  simp only [unpairCode, eval_comp, input, Part.bind_some]
  change _ = Part.some [(if remainder < root then (remainder, root)
    else (root, remainder - root)).1, (if remainder < root then (remainder, root)
    else (root, remainder - root)).2]
  by_cases less : remainder < root
  · have diff : root - remainder = (root - remainder - 1) + 1 := by omega
    rw [choose_succ_result (guard.trans (congrArg (fun n => Part.some [n]) diff)), if_pos less]
    exact evaluate_fields (.cons rem (.cons first .nil))
      (by simp only [Code.nil_eval, Part.pure_eq_some])
  · rw [choose_zero_result (guard.trans (congrArg (fun n => Part.some [n])
        (Nat.sub_eq_zero_of_le (Nat.le_of_not_gt less)))), if_neg less]
    exact evaluate_fields (.cons first (.cons (evaluate_subtract rem first) .nil))
      (by simp only [Code.nil_eval, Part.pure_eq_some])

private theorem evaluate_with_unpair (i : Nat) (body : Code) (v : List Nat) :
    (withUnpair i body).eval v =
      body.eval ((Nat.unpair (v.drop i).headI).1 :: (Nat.unpair (v.drop i).headI).2 :: v) := by
  let xy := call unpairCode [get i]
  let result := Nat.unpair (v.drop i).headI
  have split : xy.eval v = Part.some [result.1, result.2] := by
    rw [show xy = call unpairCode [get i] by rfl,
      evaluate_call unpairCode (.cons (evaluate_get i v) .nil), evaluate_unpair_code]
  have first : (Code.comp (get 0) xy).eval v = Part.some [result.1] := by
    rw [eval_comp, split, Part.bind_some]
    exact evaluate_get 0 _
  have second : (Code.comp (get 1) xy).eval v = Part.some [result.2] := by
    rw [eval_comp, split, Part.bind_some]
    exact evaluate_get 1 _
  have input : (fields [.comp (get 0) xy, .comp (get 1) xy] Code.id).eval v =
      Part.some (result.1 :: result.2 :: v) :=
    evaluate_fields (.cons first (.cons second .nil))
      (by simp only [Code.id_eval, Part.pure_eq_some])
  change (Code.comp body (fields [.comp (get 0) xy, .comp (get 1) xy] Code.id)).eval v = _
  rw [eval_comp, input, Part.bind_some]

-- Zero stops the outer fix, and one continues. In a continuing state,
-- mode zero requests [fuel, code, argument] followed by frames, and mode
-- one returns [value] followed by frames. In the frame list, zero is the
-- bottom marker. Each other frame has one tag and four saved registers.
private def requestCode (fuel code argument stack : Code) : Code :=
  fields [literal 1, literal 0, fuel, code, argument] stack

private def deliver (value stack : Code) : Code :=
  fields [literal 1, literal 1, value] stack

private def done (packed : Code) : Code := fields [literal 0, packed]
private def exhausted : Code := done (literal 0)

private def frame (tag : Nat) (a b c d stack : Code) : Code :=
  fields [literal tag, a, b, c, d] stack

-- Return dispatch receives [frame tag, value, saved registers, remaining frames].
private def returnBranches : List Code :=
  let pairLeft := requestCode (get 1) (get 2) (get 3)
    (frame 2 (get 0) (literal 0) (literal 0) (literal 0) (dropCode 5))
  let pairRight := deliver (pair (get 1) (get 0)) (dropCode 5)
  let compose := requestCode (get 1) (get 2) (get 0) (dropCode 5)
  let prec := requestCode (get 1) (get 2) (pair (get 3) (pair (get 4) (get 0))) (dropCode 5)
  let search := chooseZero (get 0)
    (deliver (get 4) (dropCode 5))
    (requestCode (predOf (get 1)) (get 2) (pair (get 3) (succOf (get 4))) (dropCode 5))
  [done (succOf (get 0)), pairLeft, pairRight, compose, prec, search]

private def onReturn : Code := select returnBranches exhausted

private def compositeBranches : List Code :=
  let pairChildren := withUnpair 0
    (requestCode (get 3) (get 0) (get 5)
      (frame 1 (get 3) (get 1) (get 5) (literal 0) (dropCode 6)))
  let compChildren := withUnpair 0
    (requestCode (get 3) (get 1) (get 5)
      (frame 3 (get 3) (get 0) (literal 0) (literal 0) (dropCode 6)))
  let recurse := withUnpair 0 (withUnpair 5
    (chooseZero (get 1)
      (requestCode (get 5) (get 2) (get 0) (dropCode 8))
      (requestCode (predOf (get 5)) (get 6) (pair (get 0) (predOf (get 1)))
        (frame 4 (get 5) (get 3) (get 0) (predOf (get 1)) (dropCode 8)))))
  let minimize := withUnpair 3
    (requestCode (get 3) (get 2) (pair (get 0) (get 1))
      (frame 5 (get 3) (get 4) (get 0) (get 1) (dropCode 6)))
  [pairChildren, recurse, compChildren, minimize]

-- Input is [payload, fuel, code, argument, stack].
private def onComposite : Code :=
  .comp (select compositeBranches exhausted)
    (fields [call remFour [get 0], call divFour [get 0]] (dropCode 1))

private def atomicBranches : List Code :=
  let zero := deliver (literal 0) (dropCode 3)
  let succ := deliver (succOf (get 2)) (dropCode 3)
  let left := withUnpair 2 (deliver (get 0) (dropCode 5))
  let right := withUnpair 2 (deliver (get 1) (dropCode 5))
  [zero, succ, left, right]

-- Input is [fuel, code, argument, stack]. Every call checks the same
-- strict argument bound, including calls with immediate instructions.
private def onRecall : Code :=
  let dispatch := Code.comp (select atomicBranches onComposite)
    (fields [get 1] Code.id)
  chooseZero (subtract (get 0) (get 2)) exhausted dispatch

private def stepCode : Code :=
  let returning := Code.comp onReturn (fields [get 1, get 0] (dropCode 2))
  select [onRecall, returning] exhausted

private theorem select_zero (branch : Code) (rest : List Code) (other : Code) (v : List Nat) :
    (select (branch :: rest) other).eval (0 :: v) = branch.eval v :=
  congrFun (Code.case_eval branch (select rest other)) (0 :: v)

private theorem select_succ (branch : Code) (rest : List Code) (other : Code)
    (n : Nat) (v : List Nat) :
    (select (branch :: rest) other).eval ((n + 1) :: v) = (select rest other).eval (n :: v) :=
  congrFun (Code.case_eval branch (select rest other)) ((n + 1) :: v)

private theorem eval_recall (k e x : Nat) (stack : List Nat) :
    stepCode.eval (0 :: k :: e :: x :: stack) = onRecall.eval (k :: e :: x :: stack) :=
  select_zero onRecall _ exhausted _

private theorem evaluate_deliver {value suffix : Code} {v stack : List Nat} {y : Nat}
    (valueRun : value.eval v = Part.some [y]) (stackRun : suffix.eval v = Part.some stack) :
    (deliver value suffix).eval v = Part.some (1 :: 1 :: y :: stack) :=
  evaluate_fields (.cons (evaluate_literal 1 _) (.cons (evaluate_literal 1 _)
    (.cons valueRun .nil))) stackRun

private theorem evaluate_recall_instruction (k e x : Nat) (stack : List Nat)
    (fits : x < k) :
    onRecall.eval (k :: e :: x :: stack) =
      (select atomicBranches onComposite).eval (e :: k :: e :: x :: stack) := by
  have code : (get 1).eval (k :: e :: x :: stack) = Part.some [e] := evaluate_get 1 _
  have fuel : (get 0).eval (k :: e :: x :: stack) = Part.some [k] := evaluate_get 0 _
  have argument : (get 2).eval (k :: e :: x :: stack) = Part.some [x] := evaluate_get 2 _
  have guard := evaluate_subtract fuel argument
  have positive : k - x = (k - x - 1) + 1 := by omega
  have input : (fields [get 1] Code.id).eval (k :: e :: x :: stack) =
      Part.some (e :: k :: e :: x :: stack) :=
    evaluate_fields (.cons code .nil) (by simp only [Code.id_eval, Part.pure_eq_some])
  unfold onRecall
  rw [choose_succ_result (guard.trans (congrArg (fun n => Part.some [n]) positive)),
    eval_comp, input, Part.bind_some]

private theorem eval_composite (op k e x : Nat) (stack : List Nat) :
    onComposite.eval (op :: k :: e :: x :: stack) =
      (select compositeBranches exhausted).eval (op % 4 :: op / 4 :: k :: e :: x :: stack) := by
  have h0 : (get 0).eval (op :: k :: e :: x :: stack) = Part.some [op] := evaluate_get 0 _
  have rem := (evaluate_call remFour (.cons h0 .nil)).trans (evaluate_rem_four op)
  have quot := (evaluate_call divFour (.cons h0 .nil)).trans (evaluate_div_four op)
  have rest : (dropCode 1).eval (op :: k :: e :: x :: stack) =
      Part.some (k :: e :: x :: stack) := evaluate_drop 1 _
  have args := evaluate_fields (.cons rem (.cons quot .nil)) rest
  simp only [onComposite, eval_comp, args, Part.bind_some, List.cons_append, List.nil_append]

private def atomicValue (e x : Nat) : Nat :=
  match e with
  | 0 => 0
  | 1 => x + 1
  | 2 => (Nat.unpair x).1
  | _ => (Nat.unpair x).2

private theorem eval_atomic (k e x : Nat) (stack : List Nat) (fits : x < k)
    (atom : e < 4) :
    stepCode.eval (0 :: k :: e :: x :: stack) =
      Part.some (1 :: 1 :: atomicValue e x :: stack) := by
  rw [eval_recall, evaluate_recall_instruction k e x stack fits, atomicBranches]
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · rw [select_zero]
    exact evaluate_deliver (evaluate_literal 0 _) (evaluate_drop 3 _)
  · rw [select_succ, select_zero]
    exact evaluate_deliver (evaluate_successor (evaluate_get 2 _)) (evaluate_drop 3 _)
  · rw [select_succ, select_succ, select_zero, evaluate_with_unpair]
    exact evaluate_deliver (evaluate_get 0 _) (evaluate_drop 5 _)
  · rw [select_succ, select_succ, select_succ, select_zero, evaluate_with_unpair]
    exact evaluate_deliver (evaluate_get 1 _) (evaluate_drop 5 _)

private theorem eval_out_of_fuel (k e x : Nat) (stack : List Nat) (exceeds : k ≤ x) :
    stepCode.eval (0 :: k :: e :: x :: stack) = Part.some [0, 0] := by
  rw [eval_recall]
  have fuel : (get 0).eval (k :: e :: x :: stack) = Part.some [k] := evaluate_get 0 _
  have argument : (get 2).eval (k :: e :: x :: stack) = Part.some [x] := evaluate_get 2 _
  have guard : (subtract (get 0) (get 2)).eval (k :: e :: x :: stack) = Part.some [0] := by
    simpa only [Nat.sub_eq_zero_of_le exceeds] using evaluate_subtract fuel argument
  unfold onRecall
  rw [choose_zero_result guard]
  exact evaluate_fields (.cons (evaluate_literal 0 _) (.cons (evaluate_literal 0 _) .nil))
    (by simp only [Code.nil_eval, Part.pure_eq_some])

private theorem evaluate_request {fuel code argument suffix : Code}
    {v stack : List Nat} {k e x : Nat}
    (hFuel : fuel.eval v = Part.some [k]) (hCode : code.eval v = Part.some [e])
    (hArgument : argument.eval v = Part.some [x])
    (hStack : suffix.eval v = Part.some stack) :
    (requestCode fuel code argument suffix).eval v = Part.some (1 :: 0 :: k :: e :: x :: stack) :=
  evaluate_fields (.cons (evaluate_literal 1 _) (.cons (evaluate_literal 0 _)
    (.cons hFuel (.cons hCode (.cons hArgument .nil))))) hStack

private theorem evaluate_frame (tag : Nat) {a b c d suffix : Code}
    {v stack : List Nat} {a' b' c' d' : Nat}
    (ha : a.eval v = Part.some [a']) (hb : b.eval v = Part.some [b'])
    (hc : c.eval v = Part.some [c']) (hd : d.eval v = Part.some [d'])
    (hStack : suffix.eval v = Part.some stack) :
    (frame tag a b c d suffix).eval v = Part.some (tag :: a' :: b' :: c' :: d' :: stack) :=
  evaluate_fields (.cons (evaluate_literal tag _)
    (.cons ha (.cons hb (.cons hc (.cons hd .nil))))) hStack

private theorem eval_composite_instruction (k op x : Nat) (stack : List Nat) (fits : x < k) :
    stepCode.eval (0 :: k :: (op + 4) :: x :: stack) =
      (select compositeBranches exhausted).eval (op % 4 :: op / 4 :: k :: (op + 4) :: x :: stack) := by
  rw [eval_recall, evaluate_recall_instruction k (op + 4) x stack fits, atomicBranches,
    select_succ, select_succ, select_succ, select_succ]
  exact eval_composite op k (op + 4) x stack

private theorem eval_pair_request (k op x a b : Nat) (stack : List Nat)
    (fits : x < k) (tag : op % 4 = 0)
    (children : Nat.unpair (op / 4) = (a, b)) :
    stepCode.eval (0 :: k :: (op + 4) :: x :: stack) =
      Part.some (1 :: 0 :: k :: a :: x :: 1 :: k :: b :: x :: 0 :: stack) := by
  rw [eval_composite_instruction k op x stack fits, tag, compositeBranches, select_zero,
    evaluate_with_unpair]
  simp only [List.drop_zero, List.headI_cons, children]
  exact evaluate_request (evaluate_get 3 _) (evaluate_get 0 _) (evaluate_get 5 _)
    (evaluate_frame 1 (evaluate_get 3 _) (evaluate_get 1 _) (evaluate_get 5 _)
      (evaluate_literal 0 _) (evaluate_drop 6 _))

private theorem eval_comp_request (k op x a b : Nat) (stack : List Nat)
    (fits : x < k) (tag : op % 4 = 2)
    (children : Nat.unpair (op / 4) = (a, b)) :
    stepCode.eval (0 :: k :: (op + 4) :: x :: stack) =
      Part.some (1 :: 0 :: k :: b :: x :: 3 :: k :: a :: 0 :: 0 :: stack) := by
  rw [eval_composite_instruction k op x stack fits, tag, compositeBranches, select_succ,
    select_succ, select_zero, evaluate_with_unpair]
  simp only [List.drop_zero, List.headI_cons, children]
  exact evaluate_request (evaluate_get 3 _) (evaluate_get 1 _) (evaluate_get 5 _)
    (evaluate_frame 3 (evaluate_get 3 _) (evaluate_get 0 _) (evaluate_literal 0 _)
      (evaluate_literal 0 _) (evaluate_drop 6 _))

private theorem eval_prec_request_base (k op x a b input : Nat) (stack : List Nat)
    (fits : x < k) (tag : op % 4 = 1)
    (children : Nat.unpair (op / 4) = (a, b)) (argument : Nat.unpair x = (input, 0)) :
    stepCode.eval (0 :: k :: (op + 4) :: x :: stack) =
      Part.some (1 :: 0 :: k :: a :: input :: stack) := by
  rw [eval_composite_instruction k op x stack fits, tag, compositeBranches, select_succ,
    select_zero, evaluate_with_unpair]
  simp only [List.drop_zero, List.headI_cons, children]
  rw [evaluate_with_unpair]
  simp only [List.drop_succ_cons, List.drop_zero, List.headI_cons, argument]
  have test : (get 1).eval (input :: 0 :: a :: b :: op / 4 :: k :: (op + 4) :: x :: stack) =
      Part.some [0] := evaluate_get 1 _
  rw [choose_zero_result test]
  exact evaluate_request (evaluate_get 5 _) (evaluate_get 2 _) (evaluate_get 0 _)
    (evaluate_drop 8 _)

private theorem evaluate_predecessor {c : Code} {v : List Nat} {x : Nat}
    (h : c.eval v = Part.some [x + 1]) : (predOf c).eval v = Part.some [x] := by
  simp only [predOf, eval_comp, h, Part.bind_some, Code.pred_eval,
    Part.pure_eq_some, List.headI_cons, Nat.pred_succ]

private theorem eval_prec_request_succ (k op x a b input index : Nat) (stack : List Nat)
    (fits : x < k) (tag : op % 4 = 1)
    (children : Nat.unpair (op / 4) = (a, b))
    (argument : Nat.unpair x = (input, index + 1)) :
    stepCode.eval (0 :: k :: (op + 4) :: x :: stack) =
      Part.some (1 :: 0 :: (k - 1) :: (op + 4) :: Nat.pair input index ::
        4 :: k :: b :: input :: index :: stack) := by
  rw [eval_composite_instruction k op x stack fits, tag, compositeBranches, select_succ,
    select_zero, evaluate_with_unpair]
  simp only [List.drop_zero, List.headI_cons, children]
  rw [evaluate_with_unpair]
  simp only [List.drop_succ_cons, List.drop_zero, List.headI_cons, argument]
  have test : (get 1).eval
      (input :: (index + 1) :: a :: b :: op / 4 :: k :: (op + 4) :: x :: stack) =
        Part.some [index + 1] := evaluate_get 1 _
  rw [choose_succ_result test]
  have positive : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le x) fits
  have exactFuel : k = k - 1 + 1 := by omega
  have beforeFuel : (predOf (get 5)).eval
      (input :: (index + 1) :: a :: b :: op / 4 :: k :: (op + 4) :: x :: stack) =
        Part.some [k - 1] :=
    evaluate_predecessor ((evaluate_get 5 _).trans (congrArg (fun n => Part.some [n]) exactFuel))
  have beforeIndex := evaluate_predecessor test
  exact evaluate_request beforeFuel (evaluate_get 6 _) (evaluate_pair (evaluate_get 0 _) beforeIndex)
    (evaluate_frame 4 (evaluate_get 5 _) (evaluate_get 3 _) (evaluate_get 0 _) beforeIndex
      (evaluate_drop 8 _))

private theorem eval_find_request (k op x input index : Nat) (stack : List Nat)
    (fits : x < k) (tag : op % 4 = 3) (argument : Nat.unpair x = (input, index)) :
    stepCode.eval (0 :: k :: (op + 4) :: x :: stack) =
      Part.some (1 :: 0 :: k :: op / 4 :: x :: 5 :: k :: (op + 4) :: input :: index :: stack) := by
  rw [eval_composite_instruction k op x stack fits, tag, compositeBranches, select_succ,
    select_succ, select_succ, select_zero, evaluate_with_unpair]
  simp only [List.drop_succ_cons, List.drop_zero, List.headI_cons, argument]
  have pairEq : Nat.pair input index = x := Nat.pair_eq_of_unpair_eq argument
  have argumentRun : (pair (get 0) (get 1)).eval
      (input :: index :: op / 4 :: k :: (op + 4) :: x :: stack) = Part.some [x] := by
    simpa only [pairEq] using evaluate_pair (x := input) (y := index)
      (evaluate_get 0 (input :: index :: op / 4 :: k :: (op + 4) :: x :: stack))
      (evaluate_get 1 _)
  exact evaluate_request (evaluate_get 3 _) (evaluate_get 2 _) argumentRun
    (evaluate_frame 5 (evaluate_get 3 _) (evaluate_get 4 _) (evaluate_get 0 _)
      (evaluate_get 1 _) (evaluate_drop 6 _))

private theorem eval_return (value tag : Nat) (stack : List Nat) :
    stepCode.eval (1 :: value :: tag :: stack) =
      (select returnBranches exhausted).eval (tag :: value :: stack) := by
  let returns := Code.comp onReturn (fields [get 1, get 0] (dropCode 2))
  change (select [onRecall, returns] exhausted).eval (1 :: value :: tag :: stack) = _
  rw [select_succ, select_zero]
  have args : (fields [get 1, get 0] (dropCode 2)).eval (value :: tag :: stack) =
      Part.some (tag :: value :: stack) :=
    evaluate_fields (.cons (evaluate_get 1 _) (.cons (evaluate_get 0 _) .nil))
      (evaluate_drop 2 _)
  change (Code.comp onReturn (fields [get 1, get 0] (dropCode 2))).eval
    (value :: tag :: stack) = _
  rw [eval_comp, args, Part.bind_some, onReturn]

private theorem eval_bottom (value : Nat) :
    stepCode.eval [1, value, 0] = Part.some [0, value + 1] := by
  rw [eval_return value 0 [], returnBranches, select_zero]
  exact evaluate_fields (.cons (evaluate_literal 0 _)
    (.cons (evaluate_successor (evaluate_get 0 _)) .nil))
    (by simp only [Code.nil_eval, Part.pure_eq_some])

private theorem eval_pair_left_return (value k b x : Nat) (stack : List Nat) :
    stepCode.eval (1 :: value :: 1 :: k :: b :: x :: 0 :: stack) =
      Part.some (1 :: 0 :: k :: b :: x :: 2 :: value :: 0 :: 0 :: 0 :: stack) := by
  rw [eval_return, returnBranches, select_succ, select_zero]
  exact evaluate_request (evaluate_get 1 _) (evaluate_get 2 _) (evaluate_get 3 _)
    (evaluate_frame 2 (evaluate_get 0 _) (evaluate_literal 0 _) (evaluate_literal 0 _)
      (evaluate_literal 0 _) (evaluate_drop 5 _))

private theorem eval_pair_right_return (a b : Nat) (stack : List Nat) :
    stepCode.eval (1 :: b :: 2 :: a :: 0 :: 0 :: 0 :: stack) =
      Part.some (1 :: 1 :: Nat.pair a b :: stack) := by
  rw [eval_return, returnBranches, select_succ, select_succ, select_zero]
  exact evaluate_deliver (evaluate_pair (evaluate_get 1 _) (evaluate_get 0 _))
    (evaluate_drop 5 _)

private theorem eval_comp_return (value k a : Nat) (stack : List Nat) :
    stepCode.eval (1 :: value :: 3 :: k :: a :: 0 :: 0 :: stack) =
      Part.some (1 :: 0 :: k :: a :: value :: stack) := by
  rw [eval_return, returnBranches, select_succ, select_succ, select_succ, select_zero]
  exact evaluate_request (evaluate_get 1 _) (evaluate_get 2 _) (evaluate_get 0 _)
    (evaluate_drop 5 _)

private theorem eval_prec_return (value k b x i : Nat) (stack : List Nat) :
    stepCode.eval (1 :: value :: 4 :: k :: b :: x :: i :: stack) =
      Part.some (1 :: 0 :: k :: b :: Nat.pair x (Nat.pair i value) :: stack) := by
  rw [eval_return, returnBranches, select_succ, select_succ, select_succ, select_succ, select_zero]
  exact evaluate_request (evaluate_get 1 _) (evaluate_get 2 _)
    (evaluate_pair (evaluate_get 3 _) (evaluate_pair (evaluate_get 4 _) (evaluate_get 0 _)))
    (evaluate_drop 5 _)

private theorem eval_find_stop (k e x i : Nat) (stack : List Nat) :
    stepCode.eval (1 :: 0 :: 5 :: k :: e :: x :: i :: stack) =
      Part.some (1 :: 1 :: i :: stack) := by
  rw [eval_return, returnBranches, select_succ, select_succ, select_succ, select_succ,
    select_succ, select_zero, choose_zero_result (evaluate_get 0 _)]
  exact evaluate_deliver (evaluate_get 4 _) (evaluate_drop 5 _)

private theorem eval_find_repeat (value k e x i : Nat) (stack : List Nat) (fuel : 0 < k) :
    stepCode.eval (1 :: (value + 1) :: 5 :: k :: e :: x :: i :: stack) =
      Part.some (1 :: 0 :: (k - 1) :: e :: Nat.pair x (i + 1) :: stack) := by
  rw [eval_return, returnBranches, select_succ, select_succ, select_succ, select_succ,
    select_succ, select_zero, choose_succ_result (evaluate_get 0 _)]
  have predecessor : (predOf (get 1)).eval ((value + 1) :: k :: e :: x :: i :: stack) =
      Part.some [k - 1] :=
    evaluate_predecessor ((evaluate_get 1 _).trans
      (congrArg (fun n => Part.some [n]) (show k = k - 1 + 1 by omega)))
  exact evaluate_request predecessor (evaluate_get 2 _)
    (evaluate_pair (evaluate_get 3 _) (evaluate_successor (evaluate_get 4 _)))
    (evaluate_drop 5 _)

/-- The fixed syntax takes [fuel, numeric code] and attempts the code
at argument zero. The object program uses neither host evaluation nor
a proof of existence to choose any part of the table. -/
def boundedBody : Code :=
  .comp (.fix stepCode) (fields [literal 0, get 0, get 1, literal 0, literal 0])

def concreteInterpreter : Code :=
  BiTagBoundedProbe.interpreter boundedBody

private def initial (k e : Nat) : List Nat := [0, k, e, 0, 0]

private def returns (out : Nat) : List Nat → Prop :=
  fun registers => stepCode.eval registers = Part.some [0, out]

private def continues (registers next : List Nat) : Prop :=
  stepCode.eval registers = Part.some (1 :: next)

private def loop (registers : List Nat) : Part (List Nat ⊕ List Nat) :=
  (stepCode.eval registers).map fun v => if v.headI = 0 then .inl v.tail else .inr v.tail

/-- Each trace edge is an equation about this fixed syntax and the full
register list. The final observation is the packed numerical result. -/
def Trace (fuel code out : Nat) : Prop :=
  ∃ regs, Relation.ReflTransGen continues (initial fuel code) regs ∧ returns out regs

private abbrev Reach := Relation.ReflTransGen continues

private def completed (start stack : List Nat) (result : Option Nat) : Prop :=
  match result with
  | none => ∃ last, Reach start last ∧ returns 0 last
  | some value => Reach start (1 :: value :: stack)

private theorem completed_prefix {start next stack : List Nat} {result : Option Nat}
    (initialPath : Reach start next) (rest : completed next stack result) :
    completed start stack result := by
  cases result with
  | none =>
    obtain ⟨last, path, stop⟩ := rest
    exact ⟨last, initialPath.trans path, stop⟩
  | some value => exact initialPath.trans rest

private theorem completed_step {start next stack : List Nat} {result : Option Nat}
    (step : continues start next) (rest : completed next stack result) :
    completed start stack result :=
  completed_prefix (.single step) rest

private theorem completed_bind {start pending stack : List Nat} {result : Option Nat}
    {follow : Nat → Option Nat} (run : completed start pending result)
    (rest : ∀ y, completed (1 :: y :: pending) stack (follow y)) :
    completed start stack (result.bind follow) := by
  cases result with
  | none =>
    change completed start stack none
    exact run
  | some value => exact completed_prefix run (rest value)

private abbrev NumberCode := Nat.Partrec.Code

private def request (k : Nat) (code : NumberCode) (x : Nat) (stack : List Nat) : List Nat :=
  0 :: k :: code.encodeCode :: x :: stack

private theorem completed_exhausted (k : Nat) (code : NumberCode) (x : Nat)
    (stack : List Nat) (exceeds : k ≤ x) :
    completed (request k code x stack) stack none :=
  ⟨_, .refl, eval_out_of_fuel k _ x stack exceeds⟩

private theorem completed_atom {code : NumberCode} (k x : Nat) (stack : List Nat)
    (fits : x < k) (atom : code.encodeCode < 4) :
    completed (request k code x stack) stack (some (atomicValue code.encodeCode x)) := by
  exact Relation.ReflTransGen.single (eval_atomic k code.encodeCode x stack fits atom)

private theorem completes (k : Nat) (code : NumberCode) (x : Nat) (stack : List Nat) :
    completed (request k code x stack) stack (Nat.Partrec.Code.evaln k code x) := by
  induction k generalizing code x stack with
  | zero =>
    simpa only [Nat.Partrec.Code.evaln] using
      completed_exhausted 0 code x stack (Nat.zero_le x)
  | succ k smallerFuel =>
    induction code generalizing x stack with
    | zero =>
      by_cases fit : x ≤ k
      · simpa [Nat.Partrec.Code.evaln, guard, fit, Nat.Partrec.Code.encodeCode, atomicValue] using
          completed_atom (code := .zero) (k + 1) x stack (Nat.lt_succ_of_le fit) (by decide)
      · simpa [Nat.Partrec.Code.evaln, guard, fit] using
          completed_exhausted (k + 1) .zero x stack (by omega)
    | succ =>
      by_cases fit : x ≤ k
      · simpa [Nat.Partrec.Code.evaln, guard, fit, Nat.Partrec.Code.encodeCode, atomicValue] using
          completed_atom (code := .succ) (k + 1) x stack (Nat.lt_succ_of_le fit) (by decide)
      · simpa [Nat.Partrec.Code.evaln, guard, fit] using
          completed_exhausted (k + 1) .succ x stack (by omega)
    | left =>
      by_cases fit : x ≤ k
      · simpa [Nat.Partrec.Code.evaln, guard, fit, Nat.Partrec.Code.encodeCode, atomicValue] using
          completed_atom (code := .left) (k + 1) x stack (Nat.lt_succ_of_le fit) (by decide)
      · simpa [Nat.Partrec.Code.evaln, guard, fit] using
          completed_exhausted (k + 1) .left x stack (by omega)
    | right =>
      by_cases fit : x ≤ k
      · simpa [Nat.Partrec.Code.evaln, guard, fit, Nat.Partrec.Code.encodeCode, atomicValue] using
          completed_atom (code := .right) (k + 1) x stack (Nat.lt_succ_of_le fit) (by decide)
      · simpa [Nat.Partrec.Code.evaln, guard, fit] using
          completed_exhausted (k + 1) .right x stack (by omega)
    | pair a b left right =>
      by_cases fit : x ≤ k
      · let op := 4 * Nat.pair a.encodeCode b.encodeCode
        have codeEq : (Nat.Partrec.Code.pair a b).encodeCode = op + 4 := by
          simp only [Nat.Partrec.Code.encodeCode, op]
          omega
        have children : Nat.unpair (op / 4) = (a.encodeCode, b.encodeCode) := by
          have div : op / 4 = Nat.pair a.encodeCode b.encodeCode := by dsimp [op]; omega
          rw [div, Nat.unpair_pair]
        have first := eval_pair_request (k + 1) op x a.encodeCode b.encodeCode stack
          (Nat.lt_succ_of_le fit) (by dsimp [op]; omega) children
        have assembled : completed (request (k + 1) (.pair a b) x stack) stack
            ((Nat.Partrec.Code.evaln (k + 1) a x).bind fun va =>
              (Nat.Partrec.Code.evaln (k + 1) b x).map (Nat.pair va)) := by
          apply completed_step (next := request (k + 1) a x (1 :: (k + 1) ::
            b.encodeCode :: x :: 0 :: stack))
          · simpa only [continues, request, codeEq] using first
          · apply completed_bind (left x _)
            intro va
            apply completed_step (eval_pair_left_return va (k + 1) b.encodeCode x stack)
            have rightRun := completed_bind (right x (2 :: va :: 0 :: 0 :: 0 :: stack))
              (stack := stack) (follow := fun vb => some (Nat.pair va vb))
              (fun vb => Relation.ReflTransGen.single (eval_pair_right_return va vb stack))
            simpa only [request, Option.map_eq_bind, Function.comp_def] using rightRun
        have result :
            (Nat.pair <$> Nat.Partrec.Code.evaln (k + 1) a x <*>
              Nat.Partrec.Code.evaln (k + 1) b x) =
            (Nat.Partrec.Code.evaln (k + 1) a x).bind (fun va =>
              (Nat.Partrec.Code.evaln (k + 1) b x).map (Nat.pair va)) := by
          cases Nat.Partrec.Code.evaln (k + 1) a x <;> rfl
        rw [Nat.Partrec.Code.evaln]
        simpa only [guard, ite_eq_left fit, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, result] using assembled
      · simpa [Nat.Partrec.Code.evaln, guard, fit] using
          completed_exhausted (k + 1) (.pair a b) x stack (by omega)
    | comp a b left right =>
      by_cases fit : x ≤ k
      · let op := 4 * Nat.pair a.encodeCode b.encodeCode + 2
        have codeEq : (Nat.Partrec.Code.comp a b).encodeCode = op + 4 := by
          simp only [Nat.Partrec.Code.encodeCode, op]
          omega
        have children : Nat.unpair (op / 4) = (a.encodeCode, b.encodeCode) := by
          have div : op / 4 = Nat.pair a.encodeCode b.encodeCode := by dsimp [op]; omega
          rw [div, Nat.unpair_pair]
        have first := eval_comp_request (k + 1) op x a.encodeCode b.encodeCode stack
          (Nat.lt_succ_of_le fit) (by dsimp [op]; omega) children
        have assembled : completed (request (k + 1) (.comp a b) x stack) stack
            ((Nat.Partrec.Code.evaln (k + 1) b x).bind (Nat.Partrec.Code.evaln (k + 1) a)) := by
          apply completed_step (next := request (k + 1) b x (3 :: (k + 1) ::
            a.encodeCode :: 0 :: 0 :: stack))
          · simpa only [continues, request, codeEq] using first
          · apply completed_bind (right x _)
            intro val
            exact completed_step (eval_comp_return val (k + 1) a.encodeCode stack) (left val stack)
        simpa [Nat.Partrec.Code.evaln, guard, fit] using assembled
      · simpa [Nat.Partrec.Code.evaln, guard, fit] using
          completed_exhausted (k + 1) (.comp a b) x stack (by omega)
    | prec a b left right =>
      by_cases fit : x ≤ k
      · let op := 4 * Nat.pair a.encodeCode b.encodeCode + 1
        have codeEq : (Nat.Partrec.Code.prec a b).encodeCode = op + 4 := by
          simp only [Nat.Partrec.Code.encodeCode, op]
          omega
        have children : Nat.unpair (op / 4) = (a.encodeCode, b.encodeCode) := by
          have div : op / 4 = Nat.pair a.encodeCode b.encodeCode := by dsimp [op]; omega
          rw [div, Nat.unpair_pair]
        have tag : op % 4 = 1 := by dsimp [op]; omega
        generalize decode : Nat.unpair x = argument
        rcases argument with ⟨input, index⟩
        cases index with
        | zero =>
          have first := eval_prec_request_base (k + 1) op x a.encodeCode b.encodeCode input
            stack (Nat.lt_succ_of_le fit) tag children decode
          have run : completed (request (k + 1) (.prec a b) x stack) stack
              (Nat.Partrec.Code.evaln (k + 1) a input) := by
            apply completed_step (next := request (k + 1) a input stack)
            · simpa only [continues, request, codeEq] using first
            · exact left input stack
          rw [Nat.Partrec.Code.evaln]
          simpa only [guard, ite_eq_left fit, Option.pure_def, Option.bind_eq_bind,
            Option.bind_some, Nat.unpaired, decode, Nat.rec_zero] using run
        | succ i =>
          have first := eval_prec_request_succ (k + 1) op x a.encodeCode b.encodeCode input i
            stack (Nat.lt_succ_of_le fit) tag children decode
          have assembled : completed (request (k + 1) (.prec a b) x stack) stack
              ((Nat.Partrec.Code.evaln k (.prec a b) (Nat.pair input i)).bind fun y =>
                Nat.Partrec.Code.evaln (k + 1) b (Nat.pair input (Nat.pair i y))) := by
            apply completed_step (next := request k (.prec a b) (Nat.pair input i)
              (4 :: (k + 1) :: b.encodeCode :: input :: i :: stack))
            · simpa only [continues, request, codeEq, Nat.add_sub_cancel] using first
            · apply completed_bind (smallerFuel (.prec a b) (Nat.pair input i) _)
              intro val
              exact completed_step (eval_prec_return val (k + 1) b.encodeCode input i stack)
                (right (Nat.pair input (Nat.pair i val)) stack)
          simpa [Nat.Partrec.Code.evaln, guard, fit, Nat.unpaired, decode] using assembled
      · simpa [Nat.Partrec.Code.evaln, guard, fit] using
          completed_exhausted (k + 1) (.prec a b) x stack (by omega)
    | rfind' a ih =>
      by_cases fit : x ≤ k
      · let op := 4 * a.encodeCode + 3
        have codeEq : (Nat.Partrec.Code.rfind' a).encodeCode = op + 4 := by
          simp only [Nat.Partrec.Code.encodeCode, op]
          omega
        have child : op / 4 = a.encodeCode := by dsimp [op]; omega
        generalize decode : Nat.unpair x = argument
        rcases argument with ⟨input, index⟩
        have first := eval_find_request (k + 1) op x input index stack (Nat.lt_succ_of_le fit)
          (by dsimp [op]; omega) decode
        have assembled : completed (request (k + 1) (.rfind' a) x stack) stack
            ((Nat.Partrec.Code.evaln (k + 1) a x).bind fun y => if y = 0 then some index
              else Nat.Partrec.Code.evaln k (.rfind' a) (Nat.pair input (index + 1))) := by
          apply completed_step (next := request (k + 1) a x (5 :: (k + 1) ::
            (Nat.Partrec.Code.rfind' a).encodeCode :: input :: index :: stack))
          · simpa only [continues, request, codeEq, child] using first
          · apply completed_bind (ih x _)
            intro y
            cases y with
            | zero =>
              change Reach (1 :: 0 :: 5 :: (k + 1) ::
                (Nat.Partrec.Code.rfind' a).encodeCode :: input :: index :: stack)
                (1 :: index :: stack)
              exact .single (eval_find_stop (k + 1) (Nat.Partrec.Code.rfind' a).encodeCode
                input index stack)
            | succ y =>
              have step := eval_find_repeat y (k + 1) (Nat.Partrec.Code.rfind' a).encodeCode input index
                stack (Nat.succ_pos _)
              have run := completed_step (next := request k (.rfind' a) (Nat.pair input (index + 1)) stack)
                (by simpa only [continues, request, Nat.add_sub_cancel] using step)
                (smallerFuel (.rfind' a) (Nat.pair input (index + 1)) stack)
              simpa only [Nat.succ_ne_zero, if_false] using run
        have original : Nat.pair input index = x := Nat.pair_eq_of_unpair_eq decode
        simpa [Nat.Partrec.Code.evaln, guard, fit, Nat.unpaired, decode, original] using assembled
      · simpa [Nat.Partrec.Code.evaln, guard, fit] using
          completed_exhausted (k + 1) (.rfind' a) x stack (by omega)

private theorem init_eval (k e : Nat) :
    (fields [literal 0, get 0, get 1, literal 0, literal 0]).eval [k, e] =
      Part.some (initial k e) := by
  change (fields [literal 0, get 0, get 1, literal 0, literal 0] Code.nil).eval [k, e] =
    Part.some (initial k e ++ [])
  refine evaluate_fields ?_ (by simp only [Code.nil_eval, Part.pure_eq_some])
  exact .cons (evaluate_literal 0 _) (.cons (evaluate_get 0 _) (.cons (evaluate_get 1 _)
    (.cons (evaluate_literal 0 _) (.cons (evaluate_literal 0 _) .nil))))

/-- With no fuel the actual object program returns the exhausted-bound
sentinel in its first loop step, for every numeric program. -/
private theorem trace_zero (e : Nat) : Trace 0 e 0 := by
  refine ⟨initial 0 e, .refl, ?_⟩
  exact eval_out_of_fuel 0 e 0 [0] (Nat.le_refl 0)

/-- The evaluator replays the pinned bounded semantics on the complete
input domain. A failed recursive call stops with the exhausted marker. -/
private theorem trace_complete (k e : Nat) : Trace k e (BiTagBoundedProbe.boundedResult k e) := by
  let code := Nat.Partrec.Code.ofNatCode e
  have number : code.encodeCode = e := by
    simpa only [code, ← Nat.Partrec.Code.encodeCode_eq, ← Nat.Partrec.Code.ofNatCode_eq] using
      (Denumerable.encode_ofNat (α := NumberCode) e)
  have run := completes k code 0 [0]
  rw [show request k code 0 [0] = initial k e by simp only [request, number, initial]] at run
  unfold BiTagBoundedProbe.boundedResult
  change Trace k e ((Nat.Partrec.Code.evaln k code 0).map Nat.succ |>.getD 0)
  cases h : Nat.Partrec.Code.evaln k code 0 with
  | none =>
    have failed : completed (initial k e) [0] none := by simpa only [h] using run
    exact failed
  | some value =>
    have finished : completed (initial k e) [0] (some value) := by simpa only [h] using run
    exact ⟨[1, value, 0], finished, eval_bottom value⟩

private theorem loop_halts {regs : List Nat} {out : Nat} (last : returns out regs) :
    [out] ∈ PFun.fix loop regs := by
  apply PFun.mem_fix_iff.mpr
  left
  change stepCode.eval regs = Part.some [0, out] at last
  rw [loop, last, Part.map_some]
  exact Part.mem_some (Sum.inl [out] : List Nat ⊕ List Nat)

private theorem loop_replay {start last : List Nat} {out : Nat}
    (path : Relation.ReflTransGen continues start last) (stop : returns out last) :
    [out] ∈ PFun.fix loop start := by
  refine Relation.ReflTransGen.head_induction_on path (loop_halts stop) ?_
  intro regs next step _ replay
  apply PFun.mem_fix_iff.mpr
  right
  refine ⟨next, ?_, replay⟩
  change stepCode.eval regs = Part.some (1 :: next) at step
  rw [loop, step, Part.map_some]
  exact Part.mem_some (Sum.inr next : List Nat ⊕ List Nat)

/-- An exact finite trace suffices for the bounded-body equation needed
by the existing search. The all-input trace obligation is separate. -/
private theorem bounded_body_of_trace {k e out : Nat} (trace : Trace k e out) :
    boundedBody.eval [k, e] = Part.some [out] := by
  obtain ⟨regs, path, stop⟩ := trace
  have start :
      boundedBody.eval [k, e] = PFun.fix loop (initial k e) := by
    calc
      _ = ((fields [literal 0, get 0, get 1, literal 0, literal 0]).eval [k, e]).bind
          (Code.fix stepCode).eval :=
        congrFun (Code.comp_eval (Code.fix stepCode)
          (fields [literal 0, get 0, get 1, literal 0, literal 0])) [k, e]
      _ = (Code.fix stepCode).eval (initial k e) :=
        (congrArg (fun p : Part (List Nat) =>
          p.bind (fun v : List Nat => (Code.fix stepCode).eval v)) (init_eval k e)).trans
          (Part.bind_some (initial k e) (fun v : List Nat => (Code.fix stepCode).eval v))
      _ = PFun.fix loop (initial k e) := congrFun (Code.fix_eval stepCode) (initial k e)
  rw [start]
  exact Part.eq_some_iff.mpr (loop_replay path stop)

/-- Every code agrees with the pinned evaluator at bound zero. -/
example (e : Nat) :
    boundedBody.eval [0, e] = Part.some [BiTagBoundedProbe.boundedResult 0 e] := by
  simp only [BiTagBoundedProbe.boundedResult, Nat.Partrec.Code.evaln, Option.map_none,
    Option.getD_none]
  exact bounded_body_of_trace (trace_zero e)

/-- The concrete program returns the exact bounded value or its
exhausted-bound marker. -/
theorem bounded_body_correct (k e : Nat) :
    boundedBody.eval [k, e] = Part.some [BiTagBoundedProbe.boundedResult k e] := by
  exact bounded_body_of_trace (trace_complete k e)

/-- This fixed syntax computes the pinned partial function on every
numerical code, including the undefined cases. -/
theorem concrete_interpreter_correct :
    ∀ e, concreteInterpreter.eval [e] =
      List.singleton <$> (Nat.Partrec.Code.ofNatCode e).eval 0 :=
  BiTagBoundedProbe.interpreter_correct bounded_body_correct

end D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
