/- GID: D5/S0/Rewriting/TypedSKPostfixLabels
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKPostfixLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A postfix stack traversal records reducibility and application choices while reversing packets. -/

import D5.S0.Rewriting.TypedSK
import D5.S0.Rewriting.TypedSKRootRewrite
import Lean.Elab.Tactic.Omega

/-! The input consists only of postfix packets. Type and context packets
leave the term stack alone. Each application replaces its two child labels
by a parent label and records a two-bit direction for the descent. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKPostfixLabels

open Complexity.StackMachine
open TypedSK (Ty Term Step)
open TypedSKRootRewrite (slots)

inductive Head where
  | neutral | k0 | s0 | s1 | k1 | s2
  deriving DecidableEq

def width : Head → Nat
  | .neutral => 0
  | .k0 => 1
  | .s0 => 2
  | .s1 => 3
  | .k1 => 4
  | .s2 => 5

def advanceHead : Head → Head
  | .k0 => .k1
  | .s0 => .s1
  | .s1 => .s2
  | _ => .neutral

def saturated : Head → Bool
  | .k1 | .s2 => true
  | _ => false

structure Label where
  head : Head
  red : Bool

def labelBits (v : Label) : Word :=
  v.red :: (List.replicate (width v.head) true ++ [false])

def combine (f x : Label) : Label :=
  ⟨advanceHead f.head, (saturated f.head || f.red) || x.red⟩

/-- The first bit selects contraction or descent. The second distinguishes S
from K or the function from the argument. A normal subtree is never entered. -/
def direction (f : Label) : Word :=
  match f.head with
  | .k1 => [true, false]
  | .s2 => [true, true]
  | _ => [false, f.red]

def label : Term → Label
  | .var _ => ⟨.neutral, false⟩
  | .k .. => ⟨.k0, false⟩
  | .s .. => ⟨.s0, false⟩
  | .app f x => combine (label f) (label x)

def trail : Term → Word
  | .app f x => direction (label f) ++ trail x ++ trail f
  | _ => []

def mergeCost (f x : Label) : Nat :=
  10 + width f.head + width x.head + width (advanceHead f.head) +
    (if saturated f.head then 2 else 0)

def extra : Term → Nat
  | .var _ => 2
  | .k .. => 3
  | .s .. => 4
  | .app f x => extra f + extra x + mergeCost (label f) (label x)

/-- Packets that are inert on the term stack, including unbounded atom names. -/
inductive Passive : Word → Prop where
  | atom (n : Nat) : Passive (false :: false :: false :: (List.replicate n true ++ [false]))
  | arrow : Passive [false, false, true]
  | emptyContext : Passive [true, true, false]
  | extend : Passive [true, true, true]

/-- The traversal preserves the annotation packets verbatim. The codec supplies
their type-level meaning. -/
inductive Form : Term → List Word → Prop where
  | var (n : Nat) :
      Form (.var n) [false :: true :: false :: (List.replicate n true ++ [false])]
  | k (a b : Ty) (ws : List Word) (h : ∀ w ∈ ws, Passive w) :
      Form (.k a b) (ws ++ [[false, true, true]])
  | s (a b c : Ty) (ws : List Word) (h : ∀ w ∈ ws, Passive w) :
      Form (.s a b c) (ws ++ [[true, false, false]])
  | app {f x : Term} {fs xs : List Word} (hf : Form f fs) (hx : Form x xs) :
      Form (.app f x) (fs ++ xs ++ [[true, false, true]])

structure Input where
  term : Term
  context : List Word
  packets : List Word
  ctx : ∀ w ∈ context, Passive w
  body : Form term packets

def Input.bytes (i : Input) : Word := (i.context ++ i.packets).flatten

def cost (i : Input) : Nat := 2 * i.bytes.length + extra i.term + 2

def result (i : Input) : Registers 4 :=
  slots [] (i.context ++ i.packets).reverse.flatten (labelBits (label i.term)) (trail i.term) []

/-- The five stacks are the input, reversed packets, subtree labels, decisions
and a one-bit temporary. States 41 through 76 merge the labels at an application. -/
def traversal : Machine := {
  «stacks» := 4,
  states := 76,
  start := 0,
  code := fun q => match q.val with
    | 0 => .pop 0 39 1 2
    | 1 => .pop 0 40 3 4
    | 2 => .pop 0 40 5 6
    | 3 => .pop 0 40 7 19
    | 4 => .pop 0 40 10 21
    | 5 => .pop 0 40 22 23
    | 6 => .pop 0 40 24 25
    | 7 => .push 1 false 8
    | 8 => .pop 0 40 18 9
    | 9 => .push 1 true 8
    | 10 => .push 1 false 11
    | 11 => .pop 0 40 20 12
    | 12 => .push 1 true 11
    | 13 => .push 1 false 0
    | 14 => .push 1 true 0
    | 15 => .push 1 false 13
    | 16 => .push 1 true 41
    | 17 => .push 1 true 14
    | 18 => .push 1 false 15
    | 19 => .push 1 true 15
    | 20 => .push 1 false 26
    | 21 => .push 1 true 27
    | 22 => .push 1 false 28
    | 23 => .push 1 true 29
    | 24 => .push 1 false 17
    | 25 => .push 1 true 17
    | 26 => .push 1 true 30
    | 27 => .push 1 true 31
    | 28 => .push 1 false 32
    | 29 => .push 1 false 16
    | 30 => .push 1 false 33
    | 31 => .push 1 false 34
    | 32 => .push 1 true 35
    | 33 => .push 2 false 36
    | 34 => .push 2 false 37
    | 35 => .push 2 false 38
    | 36 => .push 2 false 0
    | 37 => .push 2 true 36
    | 38 => .push 2 true 37
    | 39 => .halt true
    | 40 => .halt false
    | 41 => .pop 2 40 42 43
    | 42 => .pop 2 40 44 42
    | 43 => .pop 2 40 45 43
    | 44 => .pop 2 40 46 48
    | 45 => .pop 2 40 47 48
    | 46 => .push 4 false 49
    | 47 => .push 4 true 49
    | 48 => .push 4 true 50
    | 49 => .push 3 false 51
    | 50 => .push 3 true 51
    | 51 => .pop 2 40 57 52
    | 52 => .pop 2 40 58 53
    | 53 => .pop 2 40 59 54
    | 54 => .pop 2 40 60 55
    | 55 => .pop 2 40 61 56
    | 56 => .pop 2 40 62 40
    | 57 => .push 2 false 68
    | 58 => .push 2 false 64
    | 59 => .push 2 false 65
    | 60 => .push 2 false 63
    | 61 => .pop 3 40 72 72
    | 62 => .pop 3 40 73 73
    | 63 => .push 2 true 64
    | 64 => .push 2 true 65
    | 65 => .push 2 true 66
    | 66 => .push 2 true 67
    | 67 => .push 2 true 68
    | 68 => .push 3 false 69
    | 69 => .pop 4 40 70 71
    | 70 => .push 2 false 0
    | 71 => .push 2 true 0
    | 72 => .push 3 false 74
    | 73 => .push 3 true 74
    | 74 => .push 3 true 75
    | 75 => .pop 4 40 76 76
    | 76 => .push 2 false 71
    | _ => .halt false
}

private def atState (q : Fin 77) (src out labels actions tmp : Word) (fuel : Nat) :
    Option (Bool × Registers 4) :=
  run traversal fuel ⟨q, slots src out labels actions tmp⟩

private theorem get0 (src out labels actions tmp : Word) : slots src out labels actions tmp 0 = src := rfl

private theorem set_apply (registers : Registers 4) (slot index : Fin 5) (word : Word) :
    Complexity.StackMachine.set registers slot word index =
      if index = slot then word else registers index := rfl

private theorem set0 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 0 w = slots w out labels actions tmp := by
  funext j
  by_cases h : j = 0 <;> simp [slots, set_apply, h]

private theorem get1 (src out labels actions tmp : Word) : slots src out labels actions tmp 1 = out := rfl

private theorem set1 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 1 w = slots src w labels actions tmp := by
  funext j
  by_cases h : j = 1 <;> simp [slots, set_apply, h]

private theorem get2 (src out labels actions tmp : Word) : slots src out labels actions tmp 2 = labels := rfl

private theorem set2 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 2 w = slots src out w actions tmp := by
  funext j
  by_cases h : j = 2 <;> simp [slots, set_apply, h]

private theorem get3 (src out labels actions tmp : Word) : slots src out labels actions tmp 3 = actions := rfl

private theorem set3 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 3 w = slots src out labels w tmp := by
  funext j
  by_cases h : j = 3 <;> simp [slots, set_apply, h]

private theorem get4 (src out labels actions tmp : Word) : slots src out labels actions tmp 4 = tmp := rfl

private theorem set4 (src out labels actions tmp w : Word) :
    set (slots src out labels actions tmp) 4 w = slots src out labels actions w := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => Fin.elim0 j) j
  rfl

private theorem pop0 (q e z o : Fin 77) (op : traversal.code q = .pop 0 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel =
      atState (branch src e z o) (src.tail) out labels actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run traversal n
      ⟨branch (slots src out labels actions tmp (0 : Fin 5)) e z o,
        Complexity.StackMachine.set (slots src out labels actions tmp) (0 : Fin 5)
          ((slots src out labels actions tmp (0 : Fin 5)).tail)⟩ =
      run traversal n ⟨branch src e z o, slots (src.tail) out labels actions tmp⟩
    rw [get0]
    exact congrArg (fun registers : Registers 4 => run traversal n ⟨branch src e z o, registers⟩)
      (set0 src out labels actions tmp src.tail)

private theorem push1 (q : Fin 77) (bit : Bool) (next : Fin 77)
    (op : traversal.code q = .push 1 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel = atState next src (bit :: out) labels actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run traversal n
      ⟨next,
        Complexity.StackMachine.set (slots src out labels actions tmp) (1 : Fin 5)
          (bit :: (slots src out labels actions tmp (1 : Fin 5)))⟩ =
      run traversal n ⟨next, slots src (bit :: out) labels actions tmp⟩
    rw [get1]
    exact congrArg (fun registers : Registers 4 => run traversal n ⟨next, registers⟩)
      (set1 src out labels actions tmp (bit :: out))

private theorem pop2 (q e z o : Fin 77) (op : traversal.code q = .pop 2 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel =
      atState (branch labels e z o) src out (labels.tail) actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run traversal n
      ⟨branch (slots src out labels actions tmp (2 : Fin 5)) e z o,
        Complexity.StackMachine.set (slots src out labels actions tmp) (2 : Fin 5)
          ((slots src out labels actions tmp (2 : Fin 5)).tail)⟩ =
      run traversal n ⟨branch labels e z o, slots src out (labels.tail) actions tmp⟩
    rw [get2]
    exact congrArg (fun registers : Registers 4 => run traversal n ⟨branch labels e z o, registers⟩)
      (set2 src out labels actions tmp labels.tail)

private theorem push2 (q : Fin 77) (bit : Bool) (next : Fin 77)
    (op : traversal.code q = .push 2 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel = atState next src out (bit :: labels) actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run traversal n
      ⟨next,
        Complexity.StackMachine.set (slots src out labels actions tmp) (2 : Fin 5)
          (bit :: (slots src out labels actions tmp (2 : Fin 5)))⟩ =
      run traversal n ⟨next, slots src out (bit :: labels) actions tmp⟩
    rw [get2]
    exact congrArg (fun registers : Registers 4 => run traversal n ⟨next, registers⟩)
      (set2 src out labels actions tmp (bit :: labels))

private theorem pop3 (q e z o : Fin 77) (op : traversal.code q = .pop 3 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel =
      atState (branch actions e z o) src out labels (actions.tail) tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run traversal n
      ⟨branch (slots src out labels actions tmp (3 : Fin 5)) e z o,
        Complexity.StackMachine.set (slots src out labels actions tmp) (3 : Fin 5)
          ((slots src out labels actions tmp (3 : Fin 5)).tail)⟩ =
      run traversal n ⟨branch actions e z o, slots src out labels (actions.tail) tmp⟩
    rw [get3]
    exact congrArg (fun registers : Registers 4 => run traversal n ⟨branch actions e z o, registers⟩)
      (set3 src out labels actions tmp actions.tail)

private theorem push3 (q : Fin 77) (bit : Bool) (next : Fin 77)
    (op : traversal.code q = .push 3 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel = atState next src out labels (bit :: actions) tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run traversal n
      ⟨next,
        Complexity.StackMachine.set (slots src out labels actions tmp) (3 : Fin 5)
          (bit :: (slots src out labels actions tmp (3 : Fin 5)))⟩ =
      run traversal n ⟨next, slots src out labels (bit :: actions) tmp⟩
    rw [get3]
    exact congrArg (fun registers : Registers 4 => run traversal n ⟨next, registers⟩)
      (set3 src out labels actions tmp (bit :: actions))

private theorem pop4 (q e z o : Fin 77) (op : traversal.code q = .pop 4 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel =
      atState (branch tmp e z o) src out labels actions (tmp.tail) (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run traversal n
      ⟨branch (slots src out labels actions tmp (4 : Fin 5)) e z o,
        Complexity.StackMachine.set (slots src out labels actions tmp) (4 : Fin 5)
          ((slots src out labels actions tmp (4 : Fin 5)).tail)⟩ =
      run traversal n ⟨branch tmp e z o, slots src out labels actions (tmp.tail)⟩
    rw [get4]
    exact congrArg (fun registers : Registers 4 => run traversal n ⟨branch tmp e z o, registers⟩)
      (set4 src out labels actions tmp tmp.tail)

private theorem push4 (q : Fin 77) (bit : Bool) (next : Fin 77)
    (op : traversal.code q = .push 4 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel = atState next src out labels actions (bit :: tmp) (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run traversal n
      ⟨next,
        Complexity.StackMachine.set (slots src out labels actions tmp) (4 : Fin 5)
          (bit :: (slots src out labels actions tmp (4 : Fin 5)))⟩ =
      run traversal n ⟨next, slots src out labels actions (bit :: tmp)⟩
    rw [get4]
    exact congrArg (fun registers : Registers 4 => run traversal n ⟨next, registers⟩)
      (set4 src out labels actions tmp (bit :: tmp))

/-- Skip the argument's unary head while retaining its reducibility bit. -/
private theorem skipArgument (flag : Bool) (n : Nat) (src out labels actions : Word)
    (fuel : Nat) :
    atState (if flag then 43 else 42) src out (List.replicate n true ++ false :: labels)
      actions [] fuel =
    atState (if flag then 45 else 44) src out labels actions [] (fuel - (n + 1)) := by
  induction n generalizing fuel with
  | zero =>
    cases flag <;> simp [pop2 42 40 44 42 rfl, pop2 43 40 45 43 rfl, branch]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    cases flag <;> simp [pop2 42 40 44 42 rfl, pop2 43 40 45 43 rfl, branch] at ih ⊢
    all_goals rw [ih, Nat.sub_sub] <;> congr 1 <;> omega

/-- At state 51 the auxiliary bit is the disjunction of the child flags.
Saturation overrides the provisional direction on the decision stack. -/
private theorem finishHead (h : Head) (left flag : Bool) (src out labels actions : Word)
    (fuel : Nat) :
    atState 51 src out (List.replicate (width h) true ++ false :: labels)
      (left :: actions) [flag] fuel =
    atState 0 src out (labelBits ⟨advanceHead h, saturated h || flag⟩ ++ labels)
      (direction ⟨h, left⟩ ++ actions) []
      (fuel - (5 + width h + width (advanceHead h) + (if saturated h then 2 else 0))) := by
  cases h <;> cases left <;> cases flag <;>
    simp [width, advanceHead, saturated, labelBits, direction, List.replicate_succ,
      pop2 51 40 57 52 rfl, pop2 52 40 58 53 rfl, pop2 53 40 59 54 rfl,
      pop2 54 40 60 55 rfl, pop2 55 40 61 56 rfl, pop2 56 40 62 40 rfl,
      push2 57 false 68 rfl, push2 58 false 64 rfl, push2 59 false 65 rfl,
      push2 60 false 63 rfl, pop3 61 40 72 72 rfl, pop3 62 40 73 73 rfl,
      push2 63 true 64 rfl, push2 64 true 65 rfl, push2 65 true 66 rfl,
      push2 66 true 67 rfl, push2 67 true 68 rfl, push3 68 false 69 rfl,
      pop4 69 40 70 71 rfl, push2 70 false 0 rfl, push2 71 true 0 rfl,
      push3 72 false 74 rfl, push3 73 true 74 rfl, push3 74 true 75 rfl,
      pop4 75 40 76 76 rfl, push2 76 false 71 rfl, branch, Nat.sub_sub]

private theorem merge (f x : Label) (src out labels actions : Word) (fuel : Nat) :
    atState 41 src out (labelBits x ++ (labelBits f ++ labels)) actions [] fuel =
      atState 0 src out (labelBits (combine f x) ++ labels)
        (direction f ++ actions) [] (fuel - mergeCost f x) := by
  cases f with
  | mk h left =>
    cases x with
    | mk k right =>
      simp only [labelBits, List.cons_append, List.append_assoc, List.singleton_append]
      rw [pop2 41 40 42 43 rfl]
      have drop := skipArgument right (width k) src out
        (left :: (List.replicate (width h) true ++ false :: labels)) actions (fuel - 1)
      cases right <;> cases left <;> simp [branch] at drop ⊢
      all_goals
        rw [drop]
        simp only [pop2 44 40 46 48 rfl, pop2 45 40 47 48 rfl, push4 46 false 49 rfl,
          push4 47 true 49 rfl, push4 48 true 50 rfl, push3 49 false 51 rfl,
          push3 50 true 51 rfl,
          branch, List.tail_cons, finishHead, mergeCost, combine, labelBits, Bool.or_assoc,
          Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, List.cons_append,
          List.append_assoc, List.singleton_append, Nat.sub_sub]
        congr 1
        omega

private def afterHeader (a b c : Bool) : Fin 77 :=
  if a then
    if b then (if c then 25 else 24) else (if c then 23 else 22)
  else if c then (if b then 21 else 19) else (if b then 10 else 7)

private theorem readHeader (a b c : Bool) (src out labels actions : Word) (fuel : Nat) :
    atState 0 (a :: b :: c :: src) out labels actions [] fuel =
      atState (afterHeader a b c) src out labels actions [] (fuel - 3) := by
  cases a <;> cases b <;> cases c <;>
    simp only [pop0 0 39 1 2 rfl, pop0 1 40 3 4 rfl, pop0 2 40 5 6 rfl,
      pop0 3 40 7 19 rfl, pop0 4 40 10 21 rfl, pop0 5 40 22 23 rfl,
      pop0 6 40 24 25 rfl, branch, List.tail_cons, Nat.sub_sub] <;> rfl

private theorem unaryStart (b : Bool) (src out labels actions : Word) (fuel : Nat) :
    atState (afterHeader false b false) src out labels actions [] fuel =
      atState (if b then 11 else 8) src (false :: out) labels actions [] (fuel - 1) := by
  cases b <;> simp [afterHeader, push1 7 false 8 rfl, push1 10 false 11 rfl]

private theorem unaryBit (b : Bool) (src out labels actions : Word) (fuel : Nat) :
    atState (if b then 11 else 8) (true :: src) out labels actions [] fuel =
      atState (if b then 11 else 8) src (true :: out) labels actions [] (fuel - 2) := by
  cases b <;>
    simp [pop0 8 40 18 9 rfl, pop0 11 40 20 12 rfl,
      push1 9 true 8 rfl, push1 12 true 11 rfl, branch, Nat.sub_sub]

private theorem unaryRun (b : Bool) (n : Nat) (src out labels actions : Word) (fuel : Nat) :
    atState (if b then 11 else 8) (List.replicate n true ++ false :: src) out labels actions [] fuel =
      atState (if b then 20 else 18) src (List.replicate n true ++ out) labels actions []
        (fuel - (2 * n + 1)) := by
  induction n generalizing out fuel with
  | zero => cases b <;> simp [pop0 8 40 18 9 rfl, pop0 11 40 20 12 rfl, branch]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, unaryBit, ih]
    rw [← List.replicate_succ, List.replicate_succ', List.append_assoc, List.singleton_append]
    congr 1
    omega

private theorem passivePacket {word : Word} (h : Passive word)
    (src out labels actions : Word) (fuel : Nat) :
    atState 0 (word ++ src) out labels actions [] fuel =
      atState 0 src (word ++ out) labels actions [] (fuel - 2 * word.length) := by
  cases h with
  | atom n =>
    simp only [List.cons_append, List.append_assoc, List.singleton_append]
    rw [readHeader, unaryStart, unaryRun]
    simp [push1 18 false 15 rfl, push1 15 false 13 rfl, push1 13 false 0 rfl,
      Nat.sub_sub]
    congr 1
    omega
  | arrow =>
    simp [readHeader, afterHeader, push1 19 true 15 rfl, push1 15 false 13 rfl,
      push1 13 false 0 rfl, Nat.sub_sub]
  | emptyContext =>
    simp [readHeader, afterHeader, push1 24 false 17 rfl, push1 17 true 14 rfl,
      push1 14 true 0 rfl, Nat.sub_sub]
  | extend =>
    simp [readHeader, afterHeader, push1 25 true 17 rfl, push1 17 true 14 rfl,
      push1 14 true 0 rfl, Nat.sub_sub]

private theorem passiveRun (ws : List Word) (valid : ∀ w ∈ ws, Passive w)
    (src out labels actions : Word) (fuel : Nat) :
    atState 0 (ws.flatten ++ src) out labels actions [] fuel =
      atState 0 src (ws.reverse.flatten ++ out) labels actions []
        (fuel - 2 * ws.flatten.length) := by
  induction ws generalizing out fuel with
  | nil => simp
  | cons w ws ih =>
    have tail : ∀ v ∈ ws, Passive v := fun v hv => valid v (by simp [hv])
    simp only [List.flatten_cons, List.append_assoc, List.reverse_cons,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
    rw [passivePacket (valid w (by simp)), ih tail, Nat.sub_sub]
    congr 1
    omega

private theorem termRun {t : Term} {ws : List Word} (valid : Form t ws)
    (src out labels actions : Word) (fuel : Nat) :
    atState 0 (ws.flatten ++ src) out labels actions [] fuel =
      atState 0 src (ws.reverse.flatten ++ out) (labelBits (label t) ++ labels)
        (trail t ++ actions) [] (fuel - (2 * ws.flatten.length + extra t)) := by
  induction valid generalizing src out labels actions fuel with
  | var n =>
    simp only [List.flatten_cons, List.flatten_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_nil, List.cons_append, List.append_assoc, List.singleton_append]
    rw [readHeader, unaryStart, unaryRun]
    simp [push1 20 false 26 rfl, push1 26 true 30 rfl, push1 30 false 33 rfl,
      push2 33 false 36 rfl, push2 36 false 0 rfl, label, labelBits, width, extra, trail,
      Nat.sub_sub]
    congr 1
    omega
  | k a b ws h =>
    simp only [List.flatten_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [passiveRun ws h]
    simp only [List.cons_append, List.nil_append]
    rw [readHeader]
    simp [afterHeader, push1 21 true 27 rfl, push1 27 true 31 rfl, push1 31 false 34 rfl,
      push2 34 false 37 rfl, push2 37 true 36 rfl, push2 36 false 0 rfl,
      label, labelBits, width, extra, trail, Nat.sub_sub]
    congr 1
  | s a b c ws h =>
    simp only [List.flatten_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [passiveRun ws h]
    simp only [List.cons_append, List.nil_append]
    rw [readHeader]
    simp [afterHeader, push1 22 false 28 rfl, push1 28 false 32 rfl, push1 32 true 35 rfl,
      push2 35 false 38 rfl, push2 38 true 37 rfl, push2 37 true 36 rfl, push2 36 false 0 rfl,
      label, labelBits, width, extra, trail, Nat.sub_sub]
    congr 1
  | @app f x fs xs hf hx ihf ihx =>
    simp only [List.flatten_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [ihf, ihx]
    simp only [List.cons_append, List.nil_append]
    rw [readHeader]
    simp only [afterHeader, if_true, Bool.false_eq_true, if_false,
      push1 23 true 29 rfl, push1 29 false 16 rfl, push1 16 true 41 rfl, merge,
      label, extra, trail, List.cons_append, List.nil_append, List.append_assoc,
      List.length_append, List.length_cons, List.length_nil, Nat.sub_sub]
    congr 1
    omega

private theorem rootStep (f x : Term) (h : saturated (label f).head = true) :
    ∃ u, Step (.app f x) u := by
  cases f with
  | var | k | s => cases h
  | app g y =>
    cases g with
    | var | s => cases h
    | k a b => exact ⟨y, .k⟩
    | app u z =>
      cases u with
      | var | k => cases h
      | s a b c => exact ⟨.app (.app z x) (.app y x), .s⟩
      | app v w =>
        change saturated (advanceHead (advanceHead (advanceHead (label v).head))) = true at h
        cases e : (label v).head <;> simp [e, advanceHead, saturated] at h

private theorem ready (t : Term) : (label t).red = true ↔ ∃ u, Step t u := by
  constructor
  · induction t with
    | var | k | s => intro h; cases h
    | app f x ihf ihx =>
      intro h
      simp only [label, combine, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact rootStep f x h
      · obtain ⟨v, hv⟩ := ihf h
        exact ⟨.app v x, .left hv⟩
      · obtain ⟨v, hv⟩ := ihx h
        exact ⟨.app f v, .right hv⟩
  · rintro ⟨u, step⟩
    induction step with
    | k | s => rfl
    | left _ ih => simp [label, combine, ih]
    | right _ ih => simp [label, combine, ih]

/-- An exhausted scan finishes with one empty pop and one halt. -/
private theorem finish (out labels actions : Word) (fuel : Nat) :
    atState 0 [] out labels actions [] fuel =
      if 2 ≤ fuel then some (true, slots [] out labels actions []) else none := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [if_pos (by omega)]
      simp only [pop0 0 39 1 2 rfl, branch, List.tail_nil, Nat.succ_sub_one]
      rfl

def Correct (fuel : Nat) (i : Input) (observed : Option (Bool × Registers 4)) : Prop :=
  (observed = if cost i ≤ fuel then some (true, result i) else none) ∧
    ((label i.term).red = true ↔ ∃ u, Step i.term u)

/-- Every structural postfix term has a precise fuel threshold, preserved
packets, and a top label that detects a redex even below an open head. -/
theorem traversal_run (fuel : Nat) (i : Input) :
    Correct fuel i (runInput traversal fuel i.bytes) := by
  refine ⟨?_, ready i.term⟩
  have initialSlots : (initial traversal i.bytes).registers = slots i.bytes [] [] [] [] := by
    funext j
    change Fin 5 at j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    refine Fin.cases ?_ (fun j => Fin.elim0 j) j
    rfl
  change run traversal fuel ⟨0, (initial traversal i.bytes).registers⟩ = _
  rw [initialSlots]
  change atState 0 i.bytes [] [] [] [] fuel = _
  unfold Input.bytes
  rw [List.flatten_append, passiveRun i.context i.ctx]
  have step := termRun i.body [] i.context.reverse.flatten [] [] (fuel - 2 * i.context.flatten.length)
  simp only [List.append_nil] at step
  simp only [List.append_nil]
  rw [step, finish]
  simp only [cost, Input.bytes, result, List.reverse_append, List.flatten_append,
    List.length_append, List.append_nil, Nat.sub_sub]
  split <;> split <;> first | rfl | omega

end D5.S0.Rewriting.TypedSKPostfixLabels
