/- GID: D5/S0/Rewriting/TypedSKRunCode
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKRunCode
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.PartrecCode]
   utility: none
   digest: Compile a word network and either input format to a fixed numerical program. -/

import D5.S0.Rewriting.TypedSKProofAcceptance
import D5.S0.Rewriting.TypedSKValueCodec
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.Pairing

/-! Compile the local four-symbol table, the bit loader and the complete terminal
observation to the unary syntax consumed by the fixed universal interpreter. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKRunCode

open D5.S0.Computability
open D5.S0.Computability.WordNetwork
open TypedSKCodec (Bits)
open TypedSKProofAcceptance (Target readRun)
open TypedSKValueCodec (bitCode packInput packRun)
open Lax51Proofs.RamToTM (bitsValue)
open Nat.Partrec (Code)

attribute [local simp] Code.eval.eq_2

-- For the arithmetic idioms see NativeSourceSelectorCode in S3.
private theorem pair_eval (a b : Code) (n : Nat) :
    Code.eval (.pair a b) n = (a.eval n).bind (fun x => (b.eval n).map (Nat.pair x)) := by
  simp only [Code.eval, Seq.seq, Part.map_eq_map, Part.bind_map]

@[simp] private theorem comp_eval (a b : Code) (n : Nat) :
    Code.eval (.comp a b) n = (b.eval n).bind (fun m => a.eval m) := rfl

@[simp] private theorem zero_eval (n : Nat) : Code.eval .zero n = Part.some 0 := rfl
@[simp] private theorem left_eval (n : Nat) : Code.eval .left n = Part.some n.unpair.1 := rfl
@[simp] private theorem right_eval (n : Nat) : Code.eval .right n = Part.some n.unpair.2 := rfl

/-- Each combinator emits syntax and carries its total numerical interpretation. -/
private structure Scalar where
  code : Code
  value : Nat → Nat
  correct : ∀ x, code.eval x = Part.some (value x)

namespace Scalar

private def arg : Scalar := ⟨Code.id, id, Code.eval_id⟩
private def lit (n : Nat) : Scalar := ⟨Code.const n, fun _ => n, Code.eval_const n⟩
private def fst : Scalar := ⟨.left, fun n => n.unpair.1, fun _ => rfl⟩
private def snd : Scalar := ⟨.right, fun n => n.unpair.2, fun _ => rfl⟩
private def inc : Scalar := ⟨.succ, Nat.succ, fun _ => rfl⟩

private def comp (a b : Scalar) : Scalar where
  code := .comp a.code b.code
  value n := a.value (b.value n)
  correct n := by rw [comp_eval, b.correct, Part.bind_some, a.correct]

private def pair (a b : Scalar) : Scalar where
  code := .pair a.code b.code
  value n := Nat.pair (a.value n) (b.value n)
  correct n := by rw [pair_eval, a.correct, b.correct, Part.bind_some, Part.map_some]

/-- The recursive register contains the previous result. The counter is
passed separately by the primitive recursion constructor. -/
private def repeatStep (step : Scalar) : Scalar where
  code := .prec Code.id (.comp step.code (.comp .right .right))
  value n := (step.value^[n.unpair.2]) n.unpair.1
  correct n := by
    obtain ⟨x, k, rfl⟩ : ∃ x k, Nat.pair x k = n :=
      ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
    simp only [Nat.unpair_pair]
    induction k with
    | zero => rw [Code.eval_prec_zero, Code.eval_id, Function.iterate_zero_apply]
    | succ k ih =>
      rw [Code.eval_prec_succ, ih]
      simp [Part.bind_eq_bind, step.correct, Function.iterate_succ_apply']

private def pred : Scalar where
  code := .comp (.prec .zero (.comp .left .right)) (.pair .zero Code.id)
  value n := n - 1
  correct n := by
    have h (k : Nat) : Code.eval (.prec .zero (.comp .left .right))
        (Nat.pair 0 k) = Part.some (k - 1) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Code.eval_prec_succ, ih]; simp [Part.bind_eq_bind]
    simpa [pair_eval] using h n

private def positive : Scalar where
  code := .comp .left (.comp .succ (.pair .zero Code.id))
  value n := if n = 0 then 0 else 1
  correct n := by
    have h : (Nat.unpair (Nat.pair 0 n + 1)).1 = (if n = 0 then 0 else 1) := by
      cases n with
      | zero => norm_num [Nat.pair, Nat.unpair]
      | succ n =>
        cases n with
        | zero => norm_num [Nat.pair, Nat.unpair]
        | succ n =>
          have hp : Nat.pair 0 (n + 2) + 1 = Nat.pair 1 (n + 2) := by
            simp only [Nat.pair]
            split_ifs <;> omega
          rw [hp, Nat.unpair_pair]
          simp
    simpa only [comp_eval, pair_eval, Code.eval_id, zero_eval,
      Code.eval.eq_2, left_eval, PFun.coe_val,
      Part.bind_some, Part.map_some] using congrArg Part.some h

/-- A branch runs the zero case first and uses at most one successor case. -/
private def choose (test yes no : Scalar) : Scalar where
  code := .comp (.prec yes.code (.comp no.code .left))
    (.pair Code.id (.comp positive.code test.code))
  value n := if test.value n = 0 then yes.value n else no.value n
  correct n := by
    simp only [comp_eval, pair_eval, Code.eval_id, test.correct, positive.correct,
      Part.bind_some, Part.map_some]
    change Code.eval (.prec _ _) (Nat.pair n (if test.value n = 0 then 0 else 1)) = _
    split_ifs
    · exact (Code.eval_prec_zero _ _ _).trans (yes.correct n)
    · simp [Code.eval_prec_succ, yes.correct, no.correct, Part.bind_eq_bind]

private def sub (a b : Scalar) := (repeatStep pred).comp (a.pair b)
private def add (a b : Scalar) := (repeatStep inc).comp (a.pair b)
private def below (a b yes no : Scalar) := choose (sub b a) no yes

/-- A zero flag skips the body altogether. A nonzero flag executes it once. -/
private def guarded (flag body : Scalar) : Scalar where
  code := .comp (.prec .zero (.comp body.code .left))
    (.pair Code.id (.comp positive.code flag.code))
  value n := if flag.value n = 0 then 0 else body.value n
  correct n := by
    simp only [comp_eval, pair_eval, Code.eval_id, flag.correct, positive.correct,
      Part.bind_some, Part.map_some]
    change Code.eval (.prec _ _) (Nat.pair n (if flag.value n = 0 then 0 else 1)) = _
    split_ifs
    · rw [Code.eval_prec_zero, zero_eval]
    · simp [Code.eval_prec_succ, body.correct, Part.bind_eq_bind]

/-- Only the selected subtree runs. If it gives zero, both slots contain zero. -/
private def dispatch (test yes no : Scalar) : Scalar :=
  let a := guarded (choose test (lit 1) (lit 0)) yes
  let b := guarded test no
  (choose fst snd fst).comp (a.pair b)

private theorem dispatch_value (test yes no : Scalar) (n : Nat) :
    (dispatch test yes no).value n = if test.value n = 0 then yes.value n else no.value n := by
  by_cases h : test.value n = 0
  · simp [dispatch, guarded, choose, lit, comp, pair, fst, snd, h, eq_comm]
  · simp [dispatch, guarded, choose, lit, comp, pair, fst, snd, h]

private theorem sub_value (a b : Scalar) (n : Nat) :
    (sub a b).value n = a.value n - b.value n := by
  simp only [sub, comp, repeatStep, pair, Nat.unpair_pair, pred]
  generalize a.value n = x
  generalize b.value n = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; omega

private theorem add_value (a b : Scalar) (n : Nat) :
    (add a b).value n = a.value n + b.value n := by
  simp only [add, comp, repeatStep, pair, Nat.unpair_pair, inc]
  generalize a.value n = x
  generalize b.value n = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem below_value (a b yes no : Scalar) (n : Nat) :
    (below a b yes no).value n = if a.value n < b.value n then yes.value n else no.value n := by
  simp only [below, choose, sub_value]
  split_ifs <;> first | rfl | omega

/-- A cyclic remainder register increments the quotient on wraparound. -/
private def divideStep (d : Nat) : Scalar :=
  below (inc.comp snd) (lit d) (fst.pair (inc.comp snd)) ((inc.comp fst).pair (lit 0))

private def divide (d : Nat) : Scalar :=
  (repeatStep (divideStep d)).comp ((lit 0).pair arg)

private theorem divide_value (d : Nat) (hd : d = 2) (n : Nat) :
    (divide d).value n = Nat.pair (n / d) (n % d) := by
  have loop (k : Nat) : ((divideStep d).value^[k]) (Nat.pair 0 0) =
      Nat.pair (k / d) (k % d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [divideStep, below_value, comp, fst, snd, inc, lit, pair, Nat.unpair_pair]
      split_ifs <;> apply congrArg₂ Nat.pair <;> subst d <;> omega
  simp only [divide, comp, repeatStep, pair, Nat.unpair_pair, lit, arg, id_eq]
  exact loop n

/-- Use binary digits for state literals. The program for the high digits occurs
only once in the syntax, as the argument to doubling and adding a digit. -/
private def indexLit : Nat → Nat → Scalar
  | 0, _ => lit 0
  | d + 1, i => (add (add arg arg) (lit (i % 2))).comp (indexLit d (i / 2))

private theorem indexLit_value (d i n : Nat) (h : i < 2 ^ d) : (indexLit d i).value n = i := by
  induction d generalizing i with
  | zero => simp [indexLit, lit]; omega
  | succ d ih =>
    rw [Nat.pow_succ] at h
    simp only [indexLit, comp, add_value, arg, id_eq, lit, ih (i / 2) (by omega)]
    omega

/-- Divide an interval of capacity 2^d in half. The selected branch receives
the unchanged argument, with a local index measured from its own lower end. -/
private def select : Nat → List Scalar → Scalar
  | 0, xs => (xs.headD (lit 0)).comp snd
  | d + 1, xs =>
    let pivot := indexLit (d + 1) (2 ^ d)
    dispatch (sub pivot fst) ((select d (xs.drop (2 ^ d))).comp ((sub fst pivot).pair snd))
      (select d (xs.take (2 ^ d)))

private theorem select_value (d : Nat) (xs : List Scalar) (len : xs.length ≤ 2 ^ d)
    (i : Nat) (h : i < xs.length) (n : Nat) :
    (select d xs).value (Nat.pair i n) = xs[i].value n := by
  induction d generalizing xs i with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      have hi : i = 0 := by simp only [pow_zero] at len; omega
      subst i
      simp [select, comp, snd]
  | succ d ih =>
    rw [Nat.pow_succ] at len
    have pivot : 2 ^ d < 2 ^ (d + 1) := by
      rw [Nat.pow_succ]
      have := pow_pos (by decide : 0 < 2) d
      omega
    simp only [select, dispatch_value, comp, fst, snd, pair, sub_value, Nat.unpair_pair,
      indexLit_value _ _ _ pivot]
    split_ifs with hi
    · rw [ih _ (by simp; omega) _ (by simp; omega), List.getElem_drop]
      simp [Nat.add_sub_of_le (show 2 ^ d ≤ i by omega)]
    · rw [ih _ (by simp) _ (by simp; omega), List.getElem_take]

end Scalar

open Scalar

/-- Each side carries its own length, so that checking and reading a tape
are bounded by the number of represented cells. -/
private def tailNum (n : Nat) : Nat := Nat.pair (n.unpair.1 - 1) (n.unpair.2 - 1).unpair.2
private def headNum (n : Nat) : Nat := (n.unpair.2 - 1).unpair.1
private def consNum (a n : Nat) : Nat := Nat.pair (n.unpair.1 + 1) (Nat.pair a n.unpair.2 + 1)
private def listNum : List Word → Nat
  | [] => 0
  | a :: as => consNum a.val (listNum as)

private theorem list_width (xs : List Word) : (listNum xs).unpair.1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [listNum, consNum, ih]

private theorem list_nonzero (a : Word) (xs : List Word) : listNum (a :: xs) ≠ 0 := by
  intro h
  have := list_width (a :: xs)
  rw [h, Nat.unpair_zero] at this
  exact Nat.noConfusion this

private def head (s : Scalar) : Scalar := fst.comp (pred.comp (snd.comp s))
private def tail (s : Scalar) : Scalar :=
  (pred.comp (fst.comp s)).pair (snd.comp (pred.comp (snd.comp s)))
private def cons (a s : Scalar) : Scalar :=
  (inc.comp (fst.comp s)).pair (inc.comp (a.pair (snd.comp s)))

private theorem head_value (s : Scalar) (x : Nat) : (head s).value x = headNum (s.value x) := rfl
private theorem tail_value (s : Scalar) (x : Nat) : (tail s).value x = tailNum (s.value x) := rfl
private theorem cons_value (a s : Scalar) (x : Nat) :
    (cons a s).value x = consNum (a.value x) (s.value x) := rfl

private theorem head_list (xs : List Word) : headNum (listNum xs) = (xs.headD 0).val := by
  cases xs <;> simp [headNum, listNum, consNum, Nat.unpair_zero]

private theorem tail_list (xs : List Word) : tailNum (listNum xs) = listNum xs.tail := by
  cases xs with
  | nil => rfl
  | cons a xs => simp [tailNum, listNum, consNum]

private def quotient (d : Nat) (s : Scalar) : Scalar := fst.comp ((divide d).comp s)
private def residue (d : Nat) (s : Scalar) : Scalar := snd.comp ((divide d).comp s)

private theorem quotient_value (d : Nat) (hd : d = 2) (s : Scalar) (x : Nat) :
    (quotient d s).value x = s.value x / d := by
  simp [quotient, comp, fst, divide_value d hd]

private theorem residue_value (d : Nat) (hd : d = 2) (s : Scalar) (x : Nat) :
    (residue d s).value x = s.value x % d := by
  simp [residue, comp, snd, divide_value d hd]

private def twice (s : Scalar) := add s s

private theorem twice_value (s : Scalar) (x : Nat) : (twice s).value x = 2 * s.value x := by
  rw [twice, add_value]
  omega

private def cells (t : Tape) : Nat := Nat.pair (listNum t.left) (listNum t.right)
private def running (c : Config) : Nat := Nat.pair 0 (Nat.pair c.state.val (cells c.tape))

private def tickNum : Outcome → Nat
  | .next c => running c
  | .invalid .state => Nat.pair 1 0
  | .invalid .symbol => Nat.pair 2 0
  | .halt false t => Nat.pair 4 (cells t)
  | .halt true t => Nat.pair 5 (cells t)

/-- The ROM branch is generated directly from the original state and symbol
coordinates. Each destination and written word is fixed by the instruction. -/
private def instruction {states : Nat} (i : Instruction states) : Scalar :=
  let l := fst
  let r := snd
  match i with
  | .halt b => (lit (if b then 5 else 4)).pair arg
  | .move s .stay q => (lit 0).pair ((indexLit 12 q.val).pair (l.pair (cons (lit s.val) (tail r))))
  | .move s .left q =>
    let cells' := (tail l).pair (cons (head l) (cons (lit s.val) (tail r)))
    (lit 0).pair ((indexLit 12 q.val).pair cells')
  | .move s .right q => (lit 0).pair ((indexLit 12 q.val).pair ((cons (lit s.val) l).pair (tail r)))

private theorem instruction_value {states : Nat} (p : Program states)
    (i : Instruction states) (t : Tape) :
    (instruction i).value (cells t) =
      tickNum (match i with
        | .halt b => .halt b t
        | .move s d q => .next ⟨Fin.castLE p.fits q, t.update s d⟩) := by
  cases i with
  | halt b => cases b <;> rfl
  | move s d q =>
    have fits : q.val < 2 ^ 12 := q.isLt.trans_le p.fits
    cases d <;>
      simp [instruction, Scalar.pair, Scalar.lit, Scalar.fst, Scalar.snd,
        indexLit_value _ _ _ fits, cons_value, head_value, tail_value, head_list, tail_list,
        tickNum, running, cells, Tape.update, listNum, Nat.unpair_pair]

private def row {states : Nat} (p : Program states) (q : Fin states) : Scalar :=
  select 2 (List.ofFn fun s : Fin 4 => instruction p.rom[q.val][s.val])

private def table {states : Nat} (p : Program states) : Scalar :=
  select 12 (List.ofFn (row p))

private def oneTick {states : Nat} (p : Program states) : Scalar :=
  let state := fst
  let scan := head (snd.comp snd)
  let next := (table p).comp (state.pair (scan.pair snd))
  below state (indexLit 13 states)
    (below scan (lit 4) next (lit (Nat.pair 2 0))) (lit (Nat.pair 1 0))

private theorem oneTick_value {states : Nat} (p : Program states) (c : Config) :
    (oneTick p).value (Nat.pair c.state.val (cells c.tape)) = tickNum (tick p c) := by
  have fits : states < 2 ^ 13 := by have := p.fits; norm_num; omega
  simp only [oneTick, below_value, Scalar.fst, Scalar.snd, Scalar.lit, Scalar.comp,
    indexLit_value _ _ _ fits,
    Scalar.pair, Nat.unpair_pair, head_value, head_list, cells]
  split_ifs with hstate hsymbol
  · have hq : c.state.val < (List.ofFn (row p)).length := by simpa
    have hs : (c.tape.right.headD 0).val <
        (List.ofFn fun s : Fin 4 => instruction p.rom[c.state.val][s.val]).length := by
      simpa only [List.length_ofFn] using hsymbol
    have len : (List.ofFn (row p)).length ≤ 2 ^ 12 := by simpa using p.fits
    have scan : c.tape.scan.val < 4 := hsymbol
    rw [tick, dite_eq_left hstate, dite_eq_left scan]
    simp only [table, select_value _ _ len _ hq, List.getElem_ofFn, row,
      select_value 2 _ (by simp) _ hs]
    exact instruction_value p _ c.tape
  · have scan : ¬ c.tape.scan.val < 4 := hsymbol
    rw [tick, dite_eq_left hstate, dite_eq_right scan]
    rfl
  · simp [tick, hstate, tickNum]

private def advanceNumeric {states : Nat} (p : Program states) : Scalar :=
  dispatch fst ((oneTick p).comp snd) arg

private theorem advance_running {states : Nat} (p : Program states) (c : Config) :
    (advanceNumeric p).value (running c) = tickNum (tick p c) := by
  simpa [advanceNumeric, dispatch_value, Scalar.fst, Scalar.snd, Scalar.comp, running] using
    oneTick_value p c

private theorem advance_terminal {states : Nat} (p : Program states) (tag payload : Nat)
    (h : tag ≠ 0) :
    (advanceNumeric p).value (Nat.pair tag payload) = Nat.pair tag payload := by
  simp [advanceNumeric, dispatch_value, Scalar.fst, Scalar.arg, h]

private def outcomeNum (r : Option (Fault ⊕ (Bool × Tape))) : Nat :=
  match r with
  | none => 0
  | some (.inl e) => tickNum (.invalid e)
  | some (.inr (b, t)) => tickNum (.halt b t)

private def maskRunning : Scalar := choose fst (lit 0) arg

private theorem run_value {states : Nat} (p : Program states) (fuel : Nat) (c : Config) :
    maskRunning.value (((advanceNumeric p).value^[fuel]) (running c)) =
      outcomeNum (run p fuel c) := by
  induction fuel generalizing c with
  | zero =>
    simp [maskRunning, outcomeNum, running, Scalar.choose, Scalar.fst, Scalar.lit, run]
  | succ fuel ih =>
    have fixed (tag payload : Nat) (h : tag ≠ 0) :
        maskRunning.value (((advanceNumeric p).value^[fuel]) (Nat.pair tag payload)) =
          Nat.pair tag payload := by
      rw [Function.iterate_fixed (advance_terminal p tag payload h)]
      simp [maskRunning, Scalar.choose, Scalar.fst, Scalar.arg, h]
    rw [Function.iterate_succ_apply, advance_running, run]
    cases h : tick p c with
    | next c' => exact ih c'
    | invalid e => cases e <;> first | exact fixed 1 0 (by decide) | exact fixed 2 0 (by decide)
    | halt b t => cases b <;> first
      | exact fixed 4 (cells t) (by decide)
      | exact fixed 5 (cells t) (by decide)

private def inputWords (w : Bits) : List Word := w.map fun b => if b then 2 else 1

/-- Read the original width even when the remaining binary value has reached zero. -/
private def peel : Scalar :=
  (quotient 2 fst).pair (cons (inc.comp (residue 2 fst)) snd)

private theorem peel_value (w : Bits) (acc : List Word) :
    (peel.value^[w.length]) (Nat.pair (bitsValue w) (listNum acc)) =
      Nat.pair 0 (listNum ((inputWords w).reverse ++ acc)) := by
  induction w generalizing acc with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    cases b <;>
      simp only [peel, Scalar.pair, quotient_value 2 rfl, residue_value 2 rfl,
        Scalar.fst, Scalar.snd, Scalar.inc, Scalar.comp, cons_value, Nat.unpair_pair,
        bitsValue, Nat.bit_val, Bool.toNat_false, Bool.toNat_true, inputWords, List.map_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append, Bool.false_eq_true,
        ↓reduceIte]
    · rw [show (2 * bitsValue w + 0) / 2 = bitsValue w by omega,
        show (2 * bitsValue w + 0) % 2 = 0 by omega]
      simpa only [peel, Scalar.pair, quotient_value 2 rfl, residue_value 2 rfl, Scalar.fst,
        Scalar.snd, Scalar.inc, Scalar.comp, cons_value, listNum, inputWords,
        show (1 : Word).val = 1 by decide] using ih (1 :: acc)
    · rw [show (2 * bitsValue w + 1) / 2 = bitsValue w by omega,
        show (2 * bitsValue w + 1) % 2 = 1 by omega]
      simpa only [peel, Scalar.pair, quotient_value 2 rfl, residue_value 2 rfl, Scalar.fst,
        Scalar.snd, Scalar.inc, Scalar.comp, cons_value, listNum, inputWords,
        show (2 : Word).val = 2 by decide] using ih (2 :: acc)

private def turn : Scalar := (tail fst).pair (cons (head fst) snd)

private theorem turn_value (xs acc : List Word) :
    (turn.value^[xs.length]) (Nat.pair (listNum xs) (listNum acc)) =
      Nat.pair 0 (listNum (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have turn_cons : turn.value (Nat.pair (listNum (a :: xs)) (listNum acc)) =
        Nat.pair (listNum xs) (listNum (a :: acc)) := by
      simp only [turn, Scalar.pair, tail_value, head_value, cons_value, Scalar.fst, Scalar.snd,
        Nat.unpair_pair, tail_list, head_list, List.tail_cons, List.headD_cons]
      rfl
    rw [turn_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (a :: acc)

private def loadWords (suffix : Scalar) : Scalar :=
  let reversed := snd.comp ((repeatStep peel).comp ((snd.pair (lit 0)).pair fst))
  snd.comp ((repeatStep turn).comp ((reversed.pair suffix).pair fst))

private theorem loadWords_value (w : Bits) (s : Scalar) (xs : List Word)
    (h : s.value (bitCode w) = listNum xs) :
    (loadWords s).value (bitCode w) = listNum (inputWords w ++ xs) := by
  simp only [loadWords, Scalar.comp, Scalar.pair, Scalar.snd, Scalar.fst, Scalar.lit,
    Scalar.repeatStep, bitCode, Nat.unpair_pair]
  rw [show (peel.value^[w.length]) (Nat.pair (bitsValue w) 0) =
    Nat.pair 0 (listNum (inputWords w).reverse) by simpa [listNum] using peel_value w []]
  rw [Nat.unpair_pair, show s.value (Nat.pair w.length (bitsValue w)) = listNum xs from h]
  have he : (turn.value^[w.length]) (Nat.pair (listNum (inputWords w).reverse) (listNum xs)) =
      Nat.pair 0 (listNum (inputWords w ++ xs)) := by
    simpa [inputWords] using turn_value (inputWords w).reverse xs
  rw [he, Nat.unpair_pair]

private def separators (n : Nat) : Scalar :=
  (repeatStep (cons (lit 3) arg)).comp ((lit 0).pair (lit n))

private theorem separators_value (n x : Nat) :
    (separators n).value x = listNum (List.replicate n 3) := by
  simp only [separators, Scalar.comp, Scalar.repeatStep, Scalar.pair, Scalar.lit, Nat.unpair_pair]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, List.replicate_succ]
    rfl

private def loadInput {states : Nat} (target : Target states) : Scalar :=
  let tape := match target.format with
    | .bits => (lit 0).pair (loadWords (lit 0))
    | .registers n => (cons (lit 0) (lit 0)).pair
        (cons (lit 3) (loadWords (separators (n + 1))))
  (lit 0).pair ((indexLit 12 target.program.start.val).pair tape)

private theorem loadInput_value {states : Nat} (target : Target states) (w : Bits) :
    (loadInput target).value (bitCode w) = running (target.initial w) := by
  cases target with
  | mk p fmt =>
    have fit : p.start.val < 2 ^ 12 := p.start.isLt.trans_le p.fits
    cases fmt with
    | bits =>
      simp only [loadInput, Scalar.pair, indexLit_value _ _ _ fit]
      rw [loadWords_value w (lit 0) [] rfl, List.append_nil]
      rfl
    | registers n =>
      simp only [loadInput, Scalar.pair, Scalar.lit, indexLit_value _ _ _ fit, cons_value,
        loadWords_value w _ _ (separators_value (n + 1) (bitCode w)), Target.initial,
        Complexity.StackEncoding.homeTape, Complexity.StackEncoding.encodeRegisters_initial,
        running, cells, encodeTape, List.map_cons, List.map_append, List.map_replicate,
        List.map_map, listNum, encodeCell, symbolCode]
      have word : w.map (encodeCell ∘ Complexity.Symbol.bit) = inputWords w := by
        apply List.map_congr_left
        intro b _
        cases b <;> rfl
      rw [word]
      rfl

/-- Inspect every represented cell, including the part beyond the output prefix.
An out-of-alphabet cell leaves a nonzero cursor permanently. -/
private def testCell : Scalar := below (head arg) (lit 4) (tail arg) arg

private theorem testCell_value (xs : List Word) (n : Nat) (bound : xs.length ≤ n) :
    (testCell.value^[n]) (listNum xs) = 0 ↔ ∀ a ∈ xs, a.val < 4 := by
  induction xs generalizing n with
  | nil =>
    have h : testCell.value 0 = 0 := by
      simp [testCell, below_value, head_value, tail_value, headNum, tailNum,
        Scalar.arg, Scalar.lit, Nat.unpair_zero]
      rfl
    simp [listNum, Function.iterate_fixed h]
  | cons a xs ih =>
    cases n with
    | zero => simp at bound
    | succ n =>
      rw [Function.iterate_succ_apply]
      have h : testCell.value (listNum (a :: xs)) =
          if a.val < 4 then listNum xs else listNum (a :: xs) := by
        simp [testCell, below_value, head_value, tail_value, head_list, tail_list,
          Scalar.arg, Scalar.lit]
      rw [h]
      by_cases ha : a.val < 4
      · simp only [List.forall_mem_cons, ha, true_and]
        exact ih n (Nat.le_of_succ_le_succ bound)
      · have fixed : testCell.value (listNum (a :: xs)) = listNum (a :: xs) :=
          h.trans (ite_eq_right ha)
        rw [ite_eq_right ha, Function.iterate_fixed fixed]
        simp [list_nonzero, ha]

private def bad (s : Scalar) := (repeatStep testCell).comp (s.pair (fst.comp s))

private theorem bad_value (s : Scalar) (n : Nat) (xs : List Word) (h : s.value n = listNum xs) :
    (bad s).value n = 0 ↔ ∀ a ∈ xs, a.val < 4 := by
  simp only [bad, Scalar.comp, Scalar.repeatStep, Scalar.pair, Scalar.fst, Nat.unpair_pair,
    h, list_width]
  exact testCell_value xs _ (Nat.le_refl _)

private def prefixStep : Scalar :=
  choose (head fst) arg (below (head fst) (lit 3) turn arg)

private def prefixCode : Scalar :=
  snd.comp ((repeatStep prefixStep).comp ((arg.pair (lit 0)).pair fst))

private theorem prefix_value (xs : List Complexity.Symbol) (acc : List Word)
    (n : Nat) (bound : xs.length ≤ n) :
    ((prefixStep.value^[n]) (Nat.pair (listNum (xs.map encodeCell)) (listNum acc))).unpair.2 =
      listNum ((inputWords (Complexity.Tape.bits xs)).reverse ++ acc) := by
  induction xs generalizing acc n with
  | nil =>
    have h : prefixStep.value (Nat.pair 0 (listNum acc)) = Nat.pair 0 (listNum acc) := by
      simp [prefixStep, Scalar.choose, head_value, Scalar.fst, headNum, Nat.unpair_zero, Scalar.arg]
    simp [listNum, Function.iterate_fixed h, Complexity.Tape.bits, inputWords]
  | cons a xs ih =>
    cases n with
    | zero => simp at bound
    | succ n =>
      let x := Nat.pair (listNum ((a :: xs).map encodeCell)) (listNum acc)
      have h : prefixStep.value x = if (encodeCell a).val = 0 then x
          else if (encodeCell a).val < 3 then turn.value x else x := by
        simp only [x, prefixStep, Scalar.choose, head_value, below_value,
          Scalar.fst, Scalar.lit, Scalar.arg, id_eq, Nat.unpair_pair, List.map_cons, head_list,
          List.headD_cons]
      change ((prefixStep.value^[n + 1]) x).unpair.2 = _
      cases a with
      | blank | sep =>
        have fixed : prefixStep.value x = x := by rw [h]; rfl
        rw [Function.iterate_fixed fixed]
        simp [x, inputWords, Complexity.Tape.bits]
      | bit b =>
        rw [Function.iterate_succ_apply, h]
        cases b <;>
          simp only [x, turn, Scalar.pair, tail_value, head_value, cons_value, Scalar.fst,
            Scalar.snd, Nat.unpair_pair, List.map_cons, head_list, tail_list, List.tail_cons,
            List.headD_cons, encodeCell, symbolCode, Complexity.Tape.bits, inputWords,
            List.reverse_cons, List.append_assoc, List.singleton_append, Bool.false_eq_true,
            ↓reduceIte, Fin.val_one] <;> norm_num
        · exact ih (1 :: acc) n (Nat.le_of_succ_le_succ bound)
        · exact ih (2 :: acc) n (Nat.le_of_succ_le_succ bound)

private def restoreStep : Scalar :=
  let value := snd.comp snd
  let length := fst.comp snd
  let digit := pred.comp (head fst)
  choose fst arg ((tail fst).pair ((inc.comp length).pair (add (twice value) digit)))

private def restore : Scalar :=
  snd.comp ((repeatStep restoreStep).comp ((arg.pair (lit 0)).pair fst))

private theorem restore_value (xs acc : Bits) (n : Nat) (bound : xs.length ≤ n) :
    ((restoreStep.value^[n]) (Nat.pair (listNum (inputWords xs)) (bitCode acc))).unpair.2 =
      bitCode (xs.reverse ++ acc) := by
  induction xs generalizing acc n with
  | nil =>
    have h : restoreStep.value (Nat.pair 0 (bitCode acc)) = Nat.pair 0 (bitCode acc) := by
      simp [restoreStep, Scalar.choose, Scalar.fst, Scalar.arg]
    simp [inputWords, listNum, Function.iterate_fixed h]
  | cons b xs ih =>
    cases n with
    | zero => simp at bound
    | succ n =>
      rw [Function.iterate_succ_apply]
      have h : restoreStep.value (Nat.pair (listNum (inputWords (b :: xs))) (bitCode acc)) =
          Nat.pair (listNum (inputWords xs)) (bitCode (b :: acc)) := by
        have ne : listNum (inputWords (b :: xs)) ≠ 0 := list_nonzero _ _
        simp only [restoreStep, Scalar.choose, Scalar.fst, Nat.unpair_pair, ne, ↓reduceIte]
        cases b <;>
          simp [Scalar.snd, Scalar.inc,
            Scalar.comp, Scalar.pair, head_value, tail_value, headNum, tailNum, add_value,
            twice_value, inputWords, listNum, consNum, bitCode, bitsValue, Nat.bit_val, Scalar.pred]
      rw [h, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih _ n (Nat.le_of_succ_le_succ bound)

private def readPrefix := restore.comp prefixCode

private theorem readPrefix_value (xs : List Complexity.Symbol) :
    readPrefix.value (listNum (xs.map encodeCell)) = bitCode (Complexity.Tape.bits xs) := by
  have hp := prefix_value xs [] (xs.map encodeCell).length (by simp)
  rw [List.append_nil] at hp
  change ((prefixStep.value^[(xs.map encodeCell).length])
    (Nat.pair (listNum (xs.map encodeCell)) 0)).unpair.2 = _ at hp
  have hr := restore_value (Complexity.Tape.bits xs).reverse []
    (inputWords (Complexity.Tape.bits xs).reverse).length (by simp [inputWords])
  simp only [List.reverse_reverse, List.append_nil, show bitCode [] = 0 by rfl] at hr
  simp only [readPrefix, Scalar.comp, prefixCode, restore, Scalar.snd, Scalar.fst, Scalar.pair,
    Scalar.repeatStep, Scalar.lit, Scalar.arg, id_eq, Nat.unpair_pair, list_width, hp]
  simpa only [inputWords, List.map_reverse, List.length_reverse, List.length_map] using hr

private theorem decode_list (xs : List Word) :
    match xs.mapM decodeCell with
    | none => ¬ ∀ a ∈ xs, a.val < 4
    | some ys => (∀ a ∈ xs, a.val < 4) ∧ xs = ys.map encodeCell := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.mapM_cons]
    by_cases h : a.val < 4
    · have da : decodeCell a = some (symbolOfCode ⟨a.val, h⟩) := by
        simp [decodeCell, h]
      rw [da]
      cases he : xs.mapM decodeCell with
      | none => simp [he] at ih; simp [h, ih]
      | some ys =>
        simp [he] at ih
        have eq : encodeCell (symbolOfCode ⟨a.val, h⟩) = a := by
          apply Fin.ext
          change (symbolCode (symbolOfCode ⟨a.val, h⟩)).val = a.val
          have round : ∀ d : Fin 4, symbolCode (symbolOfCode d) = d := by
            decide
          rw [round]
        change (∀ x ∈ a :: xs, x.val < 4) ∧ a :: xs =
            (symbolOfCode ⟨a.val, h⟩ :: ys).map encodeCell
        exact ⟨List.forall_mem_cons.mpr ⟨h, ih.1⟩, by rw [List.map_cons, eq, ← ih.2]⟩
    · rw [show decodeCell a = none by simp [decodeCell, h]]
      change ¬ ∀ x ∈ a :: xs, x.val < 4
      simp [h]

private theorem decode_whole (t : Tape) :
    match decodeTape t with
    | none => ¬ t.Valid
    | some u => t.Valid ∧ t = encodeTape u := by
  have hl := decode_list t.left
  have hr := decode_list t.right
  unfold decodeTape
  cases he : t.left.mapM decodeCell with
  | none => simp [he] at hl; simp [Tape.Valid, hl]
  | some a =>
    simp [he] at hl
    cases hf : t.right.mapM decodeCell with
    | none => simp [hf] at hr; simp [Tape.Valid, hr]
    | some b =>
      simp [hf] at hr
      simp only [pure, Tape.Valid, encodeTape]
      exact ⟨⟨hl.1, hr.1⟩, by cases t; simp_all⟩

private def finish : Scalar :=
  let l := fst.comp snd
  let r := snd.comp snd
  let result := fst.pair (readPrefix.comp r)
  let unreadable := lit (Nat.pair 3 0)
  below fst (lit 3) arg (choose (bad l) (choose (bad r) result unreadable) unreadable)

private theorem finish_error (tag : Nat) (h : tag < 3) :
    finish.value (Nat.pair tag 0) = Nat.pair tag 0 := by
  simp only [finish, below_value, Scalar.fst, Scalar.lit, Nat.unpair_pair, h, ↓reduceIte,
    Scalar.arg, id_eq]

private theorem finish_halt (tag : Nat) (h : 3 ≤ tag) (t : Tape) :
    finish.value (Nat.pair tag (cells t)) =
      match decodeTape t with
      | none => Nat.pair 3 0
      | some u => Nat.pair tag (bitCode u.output) := by
  let x := Nat.pair tag (cells t)
  let l := fst.comp snd
  let r := snd.comp snd
  have hl : (bad l).value x = 0 ↔ ∀ a ∈ t.left, a.val < 4 :=
    bad_value l x t.left (by simp [l, x, cells, Scalar.comp, Scalar.fst, Scalar.snd])
  have hr : (bad r).value x = 0 ↔ ∀ a ∈ t.right, a.val < 4 :=
    bad_value r x t.right (by simp [r, x, cells, Scalar.comp, Scalar.snd])
  have read := decode_whole t
  simp only [finish, below_value, Scalar.choose, Scalar.lit, Scalar.pair, Scalar.comp,
    Scalar.fst, Scalar.snd, Nat.unpair_pair, not_lt_of_ge h, ↓reduceIte]
  cases he : decodeTape t with
  | none =>
    simp only [he, Tape.Valid] at read
    split_ifs with a b
    · exact False.elim (read ⟨hl.mp a, hr.mp b⟩)
    · rfl
    · rfl
  | some u =>
    simp only [he, Tape.Valid] at read
    split_ifs with a b
    · rw [read.2]
      simp only [cells, encodeTape, Nat.unpair_pair, readPrefix_value, Complexity.Tape.output]
    · exact False.elim (b (hr.mpr read.1.2))
    · exact False.elim (a (hl.mpr read.1.1))

private def bounded {states : Nat} (target : Target states) : Scalar :=
  let start := (loadInput target).comp fst
  let runCode := (repeatStep (advanceNumeric target.program)).comp (start.pair snd)
  finish.comp (maskRunning.comp runCode)

private theorem bounded_value {states : Nat} (target : Target states) (w : Bits) (fuel : Nat) :
    (bounded target).value (packInput (w, fuel)) =
      finish.value (outcomeNum (run target.program fuel (target.initial w))) := by
  simp only [bounded, packInput, Scalar.comp, Scalar.repeatStep, Scalar.pair, Scalar.snd,
    Scalar.fst, Nat.unpair_pair, loadInput_value, run_value]

/-- One closed syntax tree with neither raw input nor source fuel fixed at construction. -/
def compile {states : Nat} (target : Target states) : Code := (bounded target).code

/-- The numerical program always returns a value on a packed input. Exhaustion
is represented by the source fuel error and a halt retains the entire readout. -/
theorem compile_eval {states : Nat} (target : Target states) (w : Bits) (b : Nat) :
    (compile target).eval (packInput (w, b)) = Part.some (packRun (readRun target b w)) := by
  rw [compile, Scalar.correct, bounded_value]
  unfold readRun
  cases h : run target.program b (target.initial w) with
  | none => rw [show outcomeNum none = Nat.pair 0 0 from rfl, finish_error 0 (by decide)]; rfl
  | some raw =>
    cases raw with
    | inl fault =>
      cases fault
      · rw [show outcomeNum (some (.inl .state)) = Nat.pair 1 0 from rfl,
            finish_error 1 (by decide)]
        rfl
      · rw [show outcomeNum (some (.inl .symbol)) = Nat.pair 2 0 from rfl,
            finish_error 2 (by decide)]
        rfl
    | inr value =>
      obtain ⟨decision, tape⟩ := value
      change Part.some (finish.value (outcomeNum (some (.inr (decision, tape))))) =
        Part.some (packRun (match decodeTape tape with
          | none => .error .unreadableTape
          | some u => .ok (decision, u.output)))
      cases decision
      · simp only [outcomeNum, tickNum, finish_halt 4 (by decide)]
        cases decodeTape tape <;> rfl
      · simp only [outcomeNum, tickNum, finish_halt 5 (by decide)]
        cases decodeTape tape <;> rfl

end D5.S0.Rewriting.TypedSKRunCode
