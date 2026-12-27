/- GID: D5/S0/Rewriting/TypedSKLocate
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKLocate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite descent consumes postfix decisions and prepares the selected SK rewrite. -/

import D5.S0.Rewriting.TypedSKPostfixLabels
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKLocate

open Complexity.StackMachine
open TypedSK (Ty Term)
open TypedSKRootRewrite (Tree Subtree Redex entry inputWord outputWord slots)
open TypedSKPostfixLabels (Input Label combine label labelBits saturated direction trail result)

def leaf (b : Bool) (n : Nat) : Subtree :=
  ⟨_, 1, Tree.leaf b n⟩

def pair (a b : Bool) (x y : Subtree) : Subtree :=
  ⟨_, _, Tree.pair a b x.valid y.valid⟩

def triple (x y z : Subtree) : Subtree :=
  ⟨_, _, Tree.triple x.valid y.valid z.valid⟩

abbrev application (f x : Subtree) := pair true false x f

/-- Reverse-packet evidence over the very subtrees used by the root controller. -/
inductive TypeTree : Ty → Subtree → Prop where
  | atom (n : Nat) : TypeTree (.atom n) (leaf false n)
  | arr {a b : Ty} {A B : Subtree} (ha : TypeTree a A) (hb : TypeTree b B) :
      TypeTree (.arr a b) (pair false false B A)

inductive TermTree : Term → Subtree → Prop where
  | var (n : Nat) : TermTree (.var n) (leaf true n)
  | k {a b : Ty} {A B : Subtree} (ha : TypeTree a A) (hb : TypeTree b B) :
      TermTree (.k a b) (pair false true B A)
  | s {a b c : Ty} {A B C : Subtree} (ha : TypeTree a A) (hb : TypeTree b B)
      (hc : TypeTree c C) : TermTree (.s a b c) (triple C B A)
  | app {f x : Term} {F X : Subtree} (hf : TermTree f F) (hx : TermTree x X) :
      TermTree (.app f x) (application F X)

/-- The two extra fields certify the packet order. Only the result of the
postfix traversal is passed to the machine. -/
structure Request where
  input : Input
  termTree : Subtree
  shape : TermTree input.term termTree
  order : input.packets.reverse.flatten = termTree.bits

/-- A root contraction takes priority. A right descent requires a normal
function, even when the head is an open variable. -/
inductive Selected : Term → Term → Prop where
  | k {a b : Ty} {y x : Term} : Selected (.app (.app (.k a b) y) x) y
  | s {a b c : Ty} {g h x : Term} :
      Selected (.app (.app (.app (.s a b c) g) h) x) (.app (.app g x) (.app h x))
  | left {f g x : Term} (root : saturated (label f).head = false) (h : Selected f g) :
      Selected (.app f x) (.app g x)
  | right {f x y : Term} (root : saturated (label f).head = false)
      (normal : (label f).red = false) (h : Selected x y) : Selected (.app f x) (.app f y)

def whole : Redex → Word
  | .k pre x y b a tail => pre ++ inputWord (.k pre x y b a tail)
  | .s pre x h g c b a tail => pre ++ inputWord (.s pre x h g c b a tail)

def Witness (t : Term) (w : Subtree) (pre tail : Word) (r : Redex) : Prop :=
  whole r = pre ++ (w.bits ++ tail) ∧
    ∃ u v, Selected t u ∧ TermTree u v ∧ outputWord r = pre ++ (v.bits ++ tail)

/-- The two transfers restore the reversed packet stream to stack zero.
State 11 consumes a decision. State 26 tests the pending subtree stack. -/
def locate : Machine := {
  «stacks» := 4,
  states := 51,
  start := 0,
  code := fun q => match q.val with
    | 0 => .pop 1 3 1 2
    | 1 => .push 4 false 0
    | 2 => .push 4 true 0
    | 3 => .pop 4 6 4 5
    | 4 => .push 0 false 3
    | 5 => .push 0 true 3
    | 6 => .pop 2 51 7 9
    | 7 => .pop 2 8 7 7
    | 8 => .pop 3 10 8 8
    | 9 => .pop 2 11 9 9
    | 10 => .halt false
    | 11 => .pop 3 51 12 13
    | 12 => .pop 3 51 18 17
    | 13 => .pop 3 51 14 15
    | 14 => .pop 3 16 14 14
    | 15 => .pop 3 24 15 15
    | 16 => .push 3 false 25
    | 17 => .push 4 true 18
    | 18 => .pop 0 51 19 19
    | 19 => .push 1 true 20
    | 20 => .pop 0 51 21 21
    | 21 => .push 1 false 22
    | 22 => .pop 0 51 23 23
    | 23 => .push 1 true 26
    | 24 => .push 3 true 25
    | 25 => .halt true
    | 26 => .pop 4 11 27 27
    | 27 => .pop 0 51 28 29
    | 28 => .push 1 false 30
    | 29 => .push 1 true 31
    | 30 => .pop 0 51 32 33
    | 31 => .pop 0 51 34 35
    | 32 => .push 1 false 36
    | 33 => .push 1 true 36
    | 34 => .push 1 false 37
    | 35 => .push 1 true 38
    | 36 => .pop 0 51 39 40
    | 37 => .pop 0 51 41 42
    | 38 => .pop 0 51 43 40
    | 39 => .push 1 false 44
    | 40 => .push 1 true 46
    | 41 => .push 1 false 45
    | 42 => .push 1 true 49
    | 43 => .push 1 false 26
    | 44 => .pop 0 51 43 48
    | 45 => .push 4 true 46
    | 46 => .push 4 true 47
    | 47 => .push 4 true 26
    | 48 => .push 1 true 44
    | 49 => .pop 3 51 50 50
    | 50 => .pop 3 51 46 46
    | 51 => .halt false
    | _ => .halt false
}

private def atState (q : Fin 52) (src out labels actions tmp : Word) (fuel : Nat) :=
  run locate fuel ⟨q, slots src out labels actions tmp⟩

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

private theorem pop0 (q e z o : Fin 52) (op : locate.code q = .pop 0 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel =
      atState (branch src e z o) (src.tail) out labels actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨branch (slots src out labels actions tmp (0 : Fin 5)) e z o,
        Complexity.StackMachine.set (slots src out labels actions tmp) (0 : Fin 5)
          ((slots src out labels actions tmp (0 : Fin 5)).tail)⟩ =
      run locate n ⟨branch src e z o, slots (src.tail) out labels actions tmp⟩
    rw [get0]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨branch src e z o, registers⟩)
      (set0 src out labels actions tmp src.tail)

private theorem push1 (q : Fin 52) (bit : Bool) (next : Fin 52)
    (op : locate.code q = .push 1 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel = atState next src (bit :: out) labels actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨next,
        Complexity.StackMachine.set (slots src out labels actions tmp) (1 : Fin 5)
          (bit :: (slots src out labels actions tmp (1 : Fin 5)))⟩ =
      run locate n ⟨next, slots src (bit :: out) labels actions tmp⟩
    rw [get1]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨next, registers⟩)
      (set1 src out labels actions tmp (bit :: out))

private theorem pop2 (q e z o : Fin 52) (op : locate.code q = .pop 2 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel =
      atState (branch labels e z o) src out (labels.tail) actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨branch (slots src out labels actions tmp (2 : Fin 5)) e z o,
        Complexity.StackMachine.set (slots src out labels actions tmp) (2 : Fin 5)
          ((slots src out labels actions tmp (2 : Fin 5)).tail)⟩ =
      run locate n ⟨branch labels e z o, slots src out (labels.tail) actions tmp⟩
    rw [get2]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨branch labels e z o, registers⟩)
      (set2 src out labels actions tmp labels.tail)

private theorem push2 (q : Fin 52) (bit : Bool) (next : Fin 52)
    (op : locate.code q = .push 2 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel = atState next src out (bit :: labels) actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨next,
        Complexity.StackMachine.set (slots src out labels actions tmp) (2 : Fin 5)
          (bit :: (slots src out labels actions tmp (2 : Fin 5)))⟩ =
      run locate n ⟨next, slots src out (bit :: labels) actions tmp⟩
    rw [get2]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨next, registers⟩)
      (set2 src out labels actions tmp (bit :: labels))

private theorem pop3 (q e z o : Fin 52) (op : locate.code q = .pop 3 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel =
      atState (branch actions e z o) src out labels (actions.tail) tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨branch (slots src out labels actions tmp (3 : Fin 5)) e z o,
        Complexity.StackMachine.set (slots src out labels actions tmp) (3 : Fin 5)
          ((slots src out labels actions tmp (3 : Fin 5)).tail)⟩ =
      run locate n ⟨branch actions e z o, slots src out labels (actions.tail) tmp⟩
    rw [get3]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨branch actions e z o, registers⟩)
      (set3 src out labels actions tmp actions.tail)

private theorem push3 (q : Fin 52) (bit : Bool) (next : Fin 52)
    (op : locate.code q = .push 3 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel = atState next src out labels (bit :: actions) tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨next,
        Complexity.StackMachine.set (slots src out labels actions tmp) (3 : Fin 5)
          (bit :: (slots src out labels actions tmp (3 : Fin 5)))⟩ =
      run locate n ⟨next, slots src out labels (bit :: actions) tmp⟩
    rw [get3]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨next, registers⟩)
      (set3 src out labels actions tmp (bit :: actions))

private theorem pop4 (q e z o : Fin 52) (op : locate.code q = .pop 4 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel =
      atState (branch tmp e z o) src out labels actions (tmp.tail) (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨branch (slots src out labels actions tmp (4 : Fin 5)) e z o,
        Complexity.StackMachine.set (slots src out labels actions tmp) (4 : Fin 5)
          ((slots src out labels actions tmp (4 : Fin 5)).tail)⟩ =
      run locate n ⟨branch tmp e z o, slots src out labels actions (tmp.tail)⟩
    rw [get4]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨branch tmp e z o, registers⟩)
      (set4 src out labels actions tmp tmp.tail)

private theorem push4 (q : Fin 52) (bit : Bool) (next : Fin 52)
    (op : locate.code q = .push 4 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel = atState next src out labels actions (bit :: tmp) (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨next,
        Complexity.StackMachine.set (slots src out labels actions tmp) (4 : Fin 5)
          (bit :: (slots src out labels actions tmp (4 : Fin 5)))⟩ =
      run locate n ⟨next, slots src out labels actions (bit :: tmp)⟩
    rw [get4]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨next, registers⟩)
      (set4 src out labels actions tmp (bit :: tmp))

private theorem push0 (q : Fin 52) (bit : Bool) (next : Fin 52)
    (op : locate.code q = .push 0 bit next) (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel = atState next (bit :: src) out labels actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨next,
        Complexity.StackMachine.set (slots src out labels actions tmp) (0 : Fin 5)
          (bit :: (slots src out labels actions tmp (0 : Fin 5)))⟩ =
      run locate n ⟨next, slots (bit :: src) out labels actions tmp⟩
    rw [get0]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨next, registers⟩)
      (set0 src out labels actions tmp (bit :: src))

private theorem pop1 (q e z o : Fin 52) (op : locate.code q = .pop 1 e z o)
    (src out labels actions tmp : Word) (fuel : Nat) :
    atState q src out labels actions tmp fuel =
      atState (branch out e z o) src (out.tail) labels actions tmp (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, Nat.succ_sub_one]
    change run locate n
      ⟨branch (slots src out labels actions tmp (1 : Fin 5)) e z o,
        Complexity.StackMachine.set (slots src out labels actions tmp) (1 : Fin 5)
          ((slots src out labels actions tmp (1 : Fin 5)).tail)⟩ =
      run locate n ⟨branch out e z o, slots src (out.tail) labels actions tmp⟩
    rw [get1]
    exact congrArg (fun registers : Registers 4 => run locate n ⟨branch out e z o, registers⟩)
      (set1 src out labels actions tmp out.tail)

private def afterHeader (a b c : Bool) : Fin 52 :=
  if a then (if b then (if c then 40 else 43) else (if c then 42 else 41))
  else if c then 40 else 39

private theorem header (a b c : Bool) (src out actions marks : Word) (fuel : Nat) :
    atState 26 (a :: b :: c :: src) out [] actions (true :: marks) fuel =
      atState (afterHeader a b c) src (b :: a :: out) [] actions marks (fuel - 6) := by
  cases a <;> cases b <;> cases c <;>
    simp only [pop4 26 11 27 27 rfl, pop0 27 51 28 29 rfl, push1 28 false 30 rfl,
      push1 29 true 31 rfl, pop0 30 51 32 33 rfl, pop0 31 51 34 35 rfl,
      push1 32 false 36 rfl, push1 33 true 36 rfl, push1 34 false 37 rfl,
      push1 35 true 38 rfl, pop0 36 51 39 40 rfl, pop0 37 51 41 42 rfl,
      pop0 38 51 43 40 rfl, branch, List.tail_cons, Nat.sub_sub] <;> rfl

private theorem payload (n : Nat) (src out actions marks : Word) (fuel : Nat) :
    atState 44 (List.replicate n true ++ false :: src) out [] actions marks fuel =
      atState 26 src (false :: (List.replicate n true ++ out)) [] actions marks
        (fuel - (2 * n + 2)) := by
  induction n generalizing out fuel with
  | zero => simp [pop0 44 51 43 48 rfl, push1 43 false 26 rfl, branch, Nat.sub_sub]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, pop0 44 51 43 48 rfl]
    simp only [branch, List.tail_cons]
    rw [push1 48 true 44 rfl, ih]
    have bits : List.replicate n true ++ true :: out =
        (true :: List.replicate n true) ++ out := by
      calc
        _ = (List.replicate n true ++ [true]) ++ out :=
          (List.append_assoc (List.replicate n true) [true] out).symm
        _ = _ := by rw [← List.replicate_succ', List.replicate_succ]
    have remaining : fuel - 1 - 1 - (2 * n + 2) = fuel - (2 * (n + 1) + 2) := by omega
    rw [bits, remaining]

/-- Consume one pending position, preserving any older positions, the
unread suffix and the part of the decision stream beyond this subtree. -/
private def Skips (tree : Subtree) (ds : Word) : Prop :=
  ∃ steps : Nat, ∀ (src out actions marks : Word) (fuel : Nat),
    atState 26 (tree.bits ++ src) out [] (ds ++ actions) (true :: marks) fuel =
      atState 26 src (tree.bits.reverse ++ out) [] actions marks (fuel - steps)

private theorem skipLeaf (b : Bool) (n : Nat) : Skips (leaf b n) [] := by
  refine ⟨6 + 1 + (2 * n + 2), ?_⟩
  intro src out actions marks fuel
  simp only [leaf, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
  rw [header]
  have after : afterHeader false b false = 39 := by cases b <;> rfl
  rw [after, push1 39 false 44 rfl, payload]
  simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate, List.reverse_nil,
    List.nil_append, List.append_assoc, List.cons_append, List.singleton_append, Nat.sub_sub] <;> rfl

private def localBits (a b d e : Bool) : Word :=
  if a && !b then [d, e] else []

private theorem openPair (a b d e : Bool) (src out actions marks : Word) (fuel : Nat) :
    atState 26 (a :: b :: true :: src) out [] (localBits a b d e ++ actions)
      (true :: marks) fuel =
    atState 26 src (true :: b :: a :: out) [] actions (true :: true :: marks)
      (fuel - (9 + (localBits a b d e).length)) := by
  rw [header]
  cases a <;> cases b <;> cases d <;> cases e <;>
    simp [afterHeader, localBits, push1 40 true 46 rfl, push1 42 true 49 rfl,
      pop3 49 51 50 50 rfl, pop3 50 51 46 46 rfl, push4 46 true 47 rfl,
      push4 47 true 26 rfl, branch, Nat.sub_sub]

private theorem skipPair (a b d e : Bool) {x y : Subtree} {dx dy : Word}
    (hx : Skips x dx) (hy : Skips y dy) :
    Skips (pair a b x y) (localBits a b d e ++ (dx ++ dy)) := by
  obtain ⟨nx, ix⟩ := hx
  obtain ⟨ny, iy⟩ := hy
  refine ⟨9 + (localBits a b d e).length + nx + ny, ?_⟩
  intro src out actions marks fuel
  simp only [pair, List.append_assoc, List.cons_append, List.nil_append]
  rw [openPair, ix, iy]
  simp only [List.reverse_cons, List.reverse_append, List.append_assoc, List.cons_append,
    List.singleton_append, Nat.sub_sub] <;> rfl

private theorem skipTriple {x y z : Subtree} (hx : Skips x []) (hy : Skips y [])
    (hz : Skips z []) : Skips (triple x y z) [] := by
  obtain ⟨nx, ix⟩ := hx
  obtain ⟨ny, iy⟩ := hy
  obtain ⟨nz, iz⟩ := hz
  refine ⟨10 + nx + ny + nz, ?_⟩
  intro src out actions marks fuel
  simp only [triple, List.append_assoc, List.cons_append, List.nil_append]
  rw [header, show afterHeader true false false = 41 from rfl,
    push1 41 false 45 rfl, push4 45 true 46 rfl, push4 46 true 47 rfl, push4 47 true 26 rfl]
  simp only [List.nil_append] at ix iy iz
  rw [ix, iy, iz]
  simp only [List.reverse_cons, List.reverse_append, List.append_assoc, List.cons_append,
    List.singleton_append, Nat.sub_sub] <;> rfl

private theorem skipType {a : Ty} {w : Subtree} (h : TypeTree a w) : Skips w [] := by
  induction h with
  | atom n => exact skipLeaf false n
  | arr _ _ ih₁ ih₂ => exact skipPair false false false false ih₂ ih₁

private theorem skipTerm {t : Term} {w : Subtree} (h : TermTree t w) : Skips w (trail t) := by
  induction h with
  | var n => exact skipLeaf true n
  | k ha hb => exact skipPair false true false false (skipType hb) (skipType ha)
  | s ha hb hc => exact skipTriple (skipType hc) (skipType hb) (skipType ha)
  | @app f x F X hf hx ihf ihx =>
    have hd : ∃ d e, direction (label f) = [d, e] := by
      cases he : (label f).head <;> simp [direction, he]
    obtain ⟨d, e, hdir⟩ := hd
    have pairSkip := skipPair true false d e ihx ihf
    simpa [trail, hdir, localBits, List.append_assoc] using pairSkip

abbrev Observation := Option (Bool × Registers 4)

private def Stops (test : Nat → Observation) (b : Bool) (r : Registers 4) : Prop :=
  ∃ n, 0 < n ∧ ∀ fuel, test fuel = if n ≤ fuel then some (b, r) else none

private theorem delay {start next : Nat → Observation} {b : Bool} {r : Registers 4}
    (n : Nat) (h : ∀ fuel, start fuel = next (fuel - n)) (done : Stops next b r) :
    Stops start b r := by
  obtain ⟨k, hk, step⟩ := done
  refine ⟨n + k, by omega, ?_⟩
  intro fuel
  rw [h, step]
  split <;> split <;> first | rfl | omega

private theorem halt (q : Fin 52) (b : Bool) (op : locate.code q = .halt b)
    (src out labels actions tmp : Word) :
    Stops (atState q src out labels actions tmp) b (slots src out labels actions tmp) := by
  refine ⟨1, by decide, ?_⟩
  intro fuel
  cases fuel with
  | zero => rfl
  | succ n => simp [atState, run, op] <;> rfl

private theorem clear3 (q next : Fin 52) (op : locate.code q = .pop 3 next q q)
    (src out actions : Word) (fuel : Nat) :
    atState q src out [] actions [] fuel =
      atState next src out [] [] [] (fuel - (actions.length + 1)) := by
  induction actions generalizing fuel with
  | nil => simp [pop3 q next q q op, branch]
  | cons bit xs ih =>
    rw [pop3 q next q q op]
    cases bit <;> simp only [branch, List.tail_cons, ih, Nat.sub_sub, List.length_cons] <;>
      congr 1 <;> omega

private theorem clear2 (q next : Fin 52) (op : locate.code q = .pop 2 next q q)
    (src labels actions : Word) (fuel : Nat) :
    atState q src [] labels actions [] fuel =
      atState next src [] [] actions [] (fuel - (labels.length + 1)) := by
  induction labels generalizing fuel with
  | nil => simp [pop2 q next q q op, branch]
  | cons bit xs ih =>
    rw [pop2 q next q q op]
    cases bit <;> simp only [branch, List.tail_cons, ih, Nat.sub_sub, List.length_cons] <;>
      congr 1 <;> omega

private theorem retainRoot (b : Bool) (src out actions : Word) :
    Stops (atState 11 src out [] (true :: b :: actions) []) true (slots src out [] [b] []) := by
  apply delay (actions.length + 4) _ (halt 25 true rfl src out [] [b] [])
  intro fuel
  simp only [pop3 11 51 12 13 rfl, pop3 13 51 14 15 rfl, branch, List.tail_cons]
  cases b
  · simp only [branch, List.tail_cons, clear3 14 16 rfl, push3 16 false 25 rfl, Nat.sub_sub]
    congr 1
    omega
  · simp only [branch, List.tail_cons, clear3 15 24 rfl, push3 24 true 25 rfl, Nat.sub_sub]
    congr 1
    omega

private theorem advance (src out actions marks : Word) (fuel : Nat) :
    atState 18 (true :: false :: true :: src) out [] actions marks fuel =
      atState 26 src (true :: false :: true :: out) [] actions marks (fuel - 6) := by
  simp only [pop0 18 51 19 19 rfl, push1 19 true 20 rfl, pop0 20 51 21 21 rfl,
      push1 21 false 22 rfl, pop0 22 51 23 23 rfl, push1 23 true 26 rfl, branch, List.tail_cons, Nat.sub_sub]

private theorem enterArgument (src out actions : Word) (fuel : Nat) :
    atState 11 (true :: false :: true :: src) out [] (false :: false :: actions) [] fuel =
      atState 11 src (true :: false :: true :: out) [] actions [] (fuel - 9) := by
  simp only [pop3 11 51 12 13 rfl, pop3 12 51 18 17 rfl, advance, pop4 26 11 27 27 rfl,
    branch, List.tail_cons, List.tail_nil, Nat.sub_sub]

private theorem enterFunction {x : Subtree} {ds : Word} (h : Skips x ds)
    (src out actions : Word) :
    ∃ n, ∀ fuel,
      atState 11 (true :: false :: true :: (x.bits ++ src)) out []
        (false :: true :: (ds ++ actions)) [] fuel =
      atState 11 src (x.bits.reverse ++ (true :: false :: true :: out)) [] actions [] (fuel - n) := by
  obtain ⟨k, skip⟩ := h
  refine ⟨10 + k, ?_⟩
  intro fuel
  calc
    _ = atState 26 (x.bits ++ src) (true :: false :: true :: out) []
        (ds ++ actions) [true] (fuel - 9) := by
      simp only [pop3 11 51 12 13 rfl, pop3 12 51 18 17 rfl, push4 17 true 18 rfl,
        branch, List.tail_cons, advance, Nat.sub_sub] <;> rfl
    _ = _ := by
      rw [skip, pop4 26 11 27 27 rfl]
      have remaining : fuel - 9 - k - 1 = fuel - (10 + k) := by omega
      simp only [branch, List.tail_nil, remaining] <;> rfl

private def Found (t : Term) (w : Subtree) (pre tail more : Word) : Prop :=
  ∃ r, Witness t w pre tail r ∧
    Stops (atState 11 (w.bits ++ tail) pre.reverse [] (trail t ++ more) [])
      true (entry r).registers

private theorem atRoot {f x : Term} {F X : Subtree}
    (hf : TermTree f F) (hx : TermTree x X) (sat : saturated (label f).head = true)
    (pre tail more : Word) : Found (.app f x) (application F X) pre tail more := by
  cases hf with
  | var | k | s => cases sat
  | @app g y G Y hg hy =>
    cases hg with
    | var | s => cases sat
    | @k a b A B ha hb =>
      refine ⟨.k pre X Y B A tail, ⟨?_, y, Y, .k, hy, ?_⟩, ?_⟩
      · simp only [whole, inputWord, application, pair, List.append_assoc]
      · simp only [outputWord, List.append_assoc]
      · simpa only [entry, inputWord, application, pair, label, combine, TypedSKPostfixLabels.advanceHead,
          direction, trail, List.append_assoc, List.cons_append, List.nil_append] using
          retainRoot false (inputWord (.k pre X Y B A tail)) pre.reverse
            (trail x ++ (trail (.app (.k a b) y) ++ more))
    | @app g₀ z G₀ Z hg₀ hz =>
      cases hg₀ with
      | var | k => cases sat
      | @s a b c A B C ha hb hc =>
        refine ⟨.s pre X Y Z C B A tail, ⟨?_, _, _, .s, .app (.app hz hx) (.app hy hx), ?_⟩, ?_⟩
        · simp only [whole, inputWord, application, pair, triple, List.append_assoc]
        · simp only [outputWord, application, pair, List.append_assoc]
        · simpa only [entry, inputWord, application, pair, triple, label, combine,
            TypedSKPostfixLabels.advanceHead, direction, trail, List.append_assoc,
            List.cons_append, List.nil_append] using
            retainRoot true (inputWord (.s pre X Y Z C B A tail)) pre.reverse
              (trail x ++ (trail (.app (.app (.s a b c) z) y) ++ more))
      | @app u v U V hu hv =>
        change saturated (TypedSKPostfixLabels.advanceHead (TypedSKPostfixLabels.advanceHead
          (TypedSKPostfixLabels.advanceHead (label u).head))) = true at sat
        cases e : (label u).head <;>
          simp [e, TypedSKPostfixLabels.advanceHead, saturated] at sat

private theorem childDirection (l : Label) (h : saturated l.head = false) :
    direction l = [false, l.red] := by
  cases he : l.head <;> simp [direction, he, saturated] at h ⊢

private abbrev headerBits : Word := [true, false, true]

private theorem descend {t : Term} {w : Subtree} (shape : TermTree t w)
    (active : (label t).red = true) (pre tail more : Word) : Found t w pre tail more := by
  induction shape generalizing pre tail more with
  | var | k | s => cases active
  | @app f x F X hf hx ihf ihx =>
    cases sat : saturated (label f).head with
    | true => exact atRoot hf hx sat pre tail more
    | false =>
      have dir := childDirection (label f) sat
      cases red : (label f).red with
      | true =>
        obtain ⟨r, ⟨before, u, U, hit, tree, after⟩, stop⟩ :=
          ihf red (pre ++ (headerBits ++ X.bits)) tail more
        refine ⟨r, ⟨?_, .app u x, application U X, .left sat hit, .app tree hx, ?_⟩, ?_⟩
        · simpa only [application, pair, headerBits, List.append_assoc] using before
        · simpa only [application, pair, headerBits, List.append_assoc] using after
        · obtain ⟨n, skip⟩ := enterFunction (skipTerm hx) (F.bits ++ tail) pre.reverse
            (trail f ++ more)
          apply delay n _ stop
          intro fuel
          simp only [application, pair, trail, dir, red, headerBits, List.append_assoc,
            List.reverse_cons, List.reverse_append, List.singleton_append,
            List.cons_append, List.nil_append]
          exact skip fuel
      | false =>
        have right : (label x).red = true := by
          simpa only [label, combine, sat, red, Bool.false_or] using active
        obtain ⟨r, ⟨before, u, U, hit, tree, after⟩, stop⟩ :=
          ihx right (pre ++ headerBits) (F.bits ++ tail) (trail f ++ more)
        refine ⟨r, ⟨?_, .app f u, application F U, .right sat red hit, .app hf tree, ?_⟩, ?_⟩
        · simpa only [application, pair, headerBits, List.append_assoc] using before
        · simpa only [application, pair, headerBits, List.append_assoc] using after
        · apply delay 9 _ stop
          intro fuel
          simp only [application, pair, trail, dir, red, headerBits, List.append_assoc,
            List.reverse_append, show [true, false, true].reverse = [true, false, true] from rfl,
            List.cons_append, List.nil_append]
          exact enterArgument _ _ _ fuel

private theorem takeOne (word labels actions tmp : Word) (fuel : Nat) :
    atState 0 [] word labels actions tmp fuel =
      atState 3 [] [] labels actions (word.reverse ++ tmp) (fuel - (2 * word.length + 1)) := by
  induction word generalizing tmp fuel with
  | nil => simp [pop1 0 3 1 2 rfl, branch]
  | cons bit word ih =>
    rw [pop1 0 3 1 2 rfl]
    cases bit <;>
      simp only [branch, List.tail_cons, push4 1 false 0 rfl, push4 2 true 0 rfl, ih,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, Nat.sub_sub] <;>
      congr 1 <;> omega

private theorem takeFour (word src labels actions : Word) (fuel : Nat) :
    atState 3 src [] labels actions word fuel =
      atState 6 (word.reverse ++ src) [] labels actions [] (fuel - (2 * word.length + 1)) := by
  induction word generalizing src fuel with
  | nil => simp [pop4 3 6 4 5 rfl, branch]
  | cons bit word ih =>
    rw [pop4 3 6 4 5 rfl]
    cases bit <;>
      simp only [branch, List.tail_cons, push0 4 false 3 rfl, push0 5 true 3 rfl, ih,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, Nat.sub_sub] <;>
      congr 1 <;> omega

private theorem prepare (word labels actions : Word) (fuel : Nat) :
    atState 0 [] word labels actions [] fuel =
      atState 6 word [] labels actions [] (fuel - (4 * word.length + 2)) := by
  rw [takeOne, takeFour]
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, Nat.sub_sub]
  congr 1
  omega

private theorem normal (word head actions : Word) :
    Stops (atState 6 word [] (false :: head) actions []) false (slots word [] [] [] []) := by
  apply delay (1 + (head.length + 1) + (actions.length + 1)) _ (halt 10 false rfl word [] [] [] [])
  intro fuel
  simp only [pop2 6 51 7 9 rfl, branch, List.tail_cons, clear2 7 8 rfl, clear3 8 10 rfl,
    Nat.sub_sub] <;> rfl

private theorem ready (word head actions : Word) (fuel : Nat) :
    atState 6 word [] (true :: head) actions [] fuel =
      atState 11 word [] [] actions [] (fuel - (1 + (head.length + 1))) := by
  simp only [pop2 6 51 7 9 rfl, branch, List.tail_cons, clear2 9 11 rfl, Nat.sub_sub]

def start (i : Request) : Config locate := ⟨locate.start, result i.input⟩

def Output (i : Request) (b : Bool) (r : Registers 4) : Prop :=
  (b = false ∧ (label i.input.term).red = false ∧
    r = slots (i.input.context ++ i.input.packets).reverse.flatten [] [] [] []) ∨
  (b = true ∧ ∃ redex, Witness i.input.term i.termTree [] i.input.context.reverse.flatten redex ∧
    r = (entry redex).registers)

def AtThreshold (i : Request) (n fuel : Nat) (observed : Option (Bool × Registers 4)) : Prop :=
  ∃ b r, Output i b r ∧ observed = if n ≤ fuel then some (b, r) else none

private theorem fromLabels (i : Request) :
    ∃ b r, Output i b r ∧ Stops (fun fuel => run locate fuel (start i)) b r := by
  let stream := (i.input.context ++ i.input.packets).reverse.flatten
  let head := List.replicate (TypedSKPostfixLabels.width (label i.input.term).head) true ++ [false]
  cases active : (label i.input.term).red with
  | false =>
    refine ⟨false, slots stream [] [] [] [], .inl ⟨rfl, active, rfl⟩, ?_⟩
    apply delay (4 * stream.length + 2) _ (normal stream head (trail i.input.term))
    intro fuel
    change atState 0 [] stream (labelBits (label i.input.term)) (trail i.input.term) [] fuel = _
    rw [prepare, labelBits, active]
  | true =>
    obtain ⟨redex, ok, done⟩ := descend i.shape active [] i.input.context.reverse.flatten []
    refine ⟨true, (entry redex).registers, .inr ⟨rfl, redex, ok, rfl⟩, ?_⟩
    apply delay (4 * stream.length + 2 + (1 + (head.length + 1))) _ done
    intro fuel
    change atState 0 [] stream (labelBits (label i.input.term)) (trail i.input.term) [] fuel = _
    rw [prepare, labelBits, active, ready, Nat.sub_sub]
    simp only [stream, head, List.reverse_append, List.flatten_append, i.order, List.reverse_nil,
      List.append_nil] <;> rfl

/-- The descent accepts exactly a selected redex with its original outer bits
in place, or returns the unchanged reverse packet stream on the normal branch. -/
theorem locate_run (i : Request) :
    ∃ n, 0 < n ∧ ∀ fuel, AtThreshold i n fuel (run locate fuel (start i)) := by
  obtain ⟨b, r, ok, n, pos, run⟩ := fromLabels i
  exact ⟨n, pos, fun fuel => ⟨b, r, ok, run fuel⟩⟩

end D5.S0.Rewriting.TypedSKLocate
