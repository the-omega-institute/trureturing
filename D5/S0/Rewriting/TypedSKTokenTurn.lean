/- GID: D5/S0/Rewriting/TypedSKTokenTurn
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKTokenTurn
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite stack controller reverses marked blocks with an exact fuel threshold. -/

import D5.S0.Computability.BinaryMachine.StackMachine
import Lean.Elab.Tactic.Omega

/-! A finite controller reverses a sequence of complete marked blocks. -/

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKTokenTurn

open Complexity.StackMachine

/-- A three-bit header has a unary payload precisely when its outer bits are both zero. -/
inductive Packet : Word → Prop where
  | plain (a b c : Bool) (h : a = true ∨ c = true) : Packet [a, b, c]
  | unary (b : Bool) (n : Nat) :
      Packet (false :: b :: false :: (List.replicate n true ++ [false]))

/-- Reverse the order of complete blocks and return the result to register zero. -/
def turn : Machine := {
  «stacks» := 2,
  states := 34,
  start := 0,
  code := fun q => match q.val with
    | 0 => .pop 0 27 1 2
    | 1 => .pop 0 34 3 4
    | 2 => .pop 0 34 5 6
    | 3 => .pop 0 34 7 20
    | 4 => .pop 0 34 10 22
    | 5 => .pop 0 34 23 24
    | 6 => .pop 0 34 25 26
    | 7 => .push 1 false 8
    | 8 => .pop 0 34 19 9
    | 9 => .push 1 true 8
    | 10 => .push 1 false 11
    | 11 => .pop 0 34 21 12
    | 12 => .push 1 true 11
    | 13 => .push 1 false 0
    | 14 => .push 1 true 0
    | 15 => .push 1 false 13
    | 16 => .push 1 true 13
    | 17 => .push 1 false 14
    | 18 => .push 1 true 14
    | 19 => .push 1 false 15
    | 20 => .push 1 true 15
    | 21 => .push 1 false 16
    | 22 => .push 1 true 16
    | 23 => .push 1 false 17
    | 24 => .push 1 true 17
    | 25 => .push 1 false 18
    | 26 => .push 1 true 18
    | 27 => .pop 1 30 28 29
    | 28 => .push 2 false 27
    | 29 => .push 2 true 27
    | 30 => .pop 2 33 31 32
    | 31 => .push 0 false 30
    | 32 => .push 0 true 30
    | 33 => .halt true
    | _ => .halt false
}

/-- The register order is input or output, reversed packets, and transfer scratch. -/
def slots (xs ys zs : Word) : Registers turn.stacks := fun i =>
  match i.val with
  | 0 => xs
  | 1 => ys
  | _ => zs

private def atState (q : Fin 35) (xs ys zs : Word) (fuel : Nat) :=
  run turn fuel ⟨q, slots xs ys zs⟩

private theorem slot_cases {P : Fin 3 → Prop} (j : Fin 3)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : P j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact h0
  · refine Fin.cases ?_ (fun k => ?_) i
    · exact h1
    · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
      exact h2

private theorem get0 (xs ys zs : Word) : slots xs ys zs 0 = xs := rfl

private theorem set0 (xs ys zs word : Word) :
    set (slots xs ys zs) 0 word = slots word ys zs := by
  funext j
  change Fin 3 at j
  apply slot_cases j <;> rfl

private theorem get1 (xs ys zs : Word) : slots xs ys zs 1 = ys := rfl

private theorem set1 (xs ys zs word : Word) :
    set (slots xs ys zs) 1 word = slots xs word zs := by
  funext j
  change Fin 3 at j
  apply slot_cases j <;> rfl

private theorem get2 (xs ys zs : Word) : slots xs ys zs 2 = zs := rfl

private theorem set2 (xs ys zs word : Word) :
    set (slots xs ys zs) 2 word = slots xs ys word := by
  funext j
  change Fin 3 at j
  apply slot_cases j <;> rfl

private theorem pop0 (q e z o : Fin 35) (op : turn.code q = .pop 0 e z o)
    (xs ys zs : Word) (fuel : Nat) :
    atState q xs ys zs fuel =
      atState (branch xs e z o) xs.tail ys zs (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, get0, set0, Nat.succ_sub_one]
    rfl

private theorem push0 (q : Fin 35) (bit : Bool) (next : Fin 35)
    (op : turn.code q = .push 0 bit next) (xs ys zs : Word) (fuel : Nat) :
    atState q xs ys zs fuel = atState next (bit :: xs) ys zs (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n => simp only [atState, run, op, get0, set0, Nat.succ_sub_one]

private theorem pop1 (q e z o : Fin 35) (op : turn.code q = .pop 1 e z o)
    (xs ys zs : Word) (fuel : Nat) :
    atState q xs ys zs fuel =
      atState (branch ys e z o) xs ys.tail zs (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, get1, set1, Nat.succ_sub_one]
    rfl

private theorem push1 (q : Fin 35) (bit : Bool) (next : Fin 35)
    (op : turn.code q = .push 1 bit next) (xs ys zs : Word) (fuel : Nat) :
    atState q xs ys zs fuel = atState next xs (bit :: ys) zs (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n => simp only [atState, run, op, get1, set1, Nat.succ_sub_one]

private theorem pop2 (q e z o : Fin 35) (op : turn.code q = .pop 2 e z o)
    (xs ys zs : Word) (fuel : Nat) :
    atState q xs ys zs fuel =
      atState (branch zs e z o) xs ys zs.tail (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [atState, run, op, get2, set2, Nat.succ_sub_one]
    rfl

private theorem push2 (q : Fin 35) (bit : Bool) (next : Fin 35)
    (op : turn.code q = .push 2 bit next) (xs ys zs : Word) (fuel : Nat) :
    atState q xs ys zs fuel = atState next xs ys (bit :: zs) (fuel - 1) := by
  cases fuel with
  | zero => rfl
  | succ n => simp only [atState, run, op, get2, set2, Nat.succ_sub_one]

private def emitState (a b c : Bool) : Fin 35 :=
  if a then
    if b then (if c then 26 else 25) else (if c then 24 else 23)
  else
    if b then (if c then 22 else 21) else (if c then 20 else 19)

private def afterHeader (a b c : Bool) : Fin 35 :=
  if a = false ∧ c = false then (if b then 10 else 7) else emitState a b c

private theorem read_header (a b c : Bool) (xs ys : Word) (fuel : Nat) :
    atState 0 (a :: b :: c :: xs) ys [] fuel =
      atState (afterHeader a b c) xs ys [] (fuel - 3) := by
  cases a <;> cases b <;> cases c <;>
    simp only [pop0 0 27 1 2 rfl, pop0 1 34 3 4 rfl, pop0 2 34 5 6 rfl,
      pop0 3 34 7 20 rfl, pop0 4 34 10 22 rfl, pop0 5 34 23 24 rfl, pop0 6 34 25 26 rfl,
      branch, List.tail_cons, Nat.sub_sub] <;> rfl

private theorem emit_header (a b c : Bool) (xs ys : Word) (fuel : Nat) :
    atState (emitState a b c) xs ys [] fuel =
      atState 0 xs (a :: b :: c :: ys) [] (fuel - 3) := by
  cases a <;> cases b <;> cases c <;>
    simp [emitState,
      push1 19 false 15 rfl, push1 20 true 15 rfl, push1 21 false 16 rfl, push1 22 true 16 rfl,
      push1 23 false 17 rfl, push1 24 true 17 rfl, push1 25 false 18 rfl, push1 26 true 18 rfl,
      push1 15 false 13 rfl, push1 16 true 13 rfl, push1 17 false 14 rfl, push1 18 true 14 rfl,
      push1 13 false 0 rfl, push1 14 true 0 rfl, Nat.sub_sub] <;> rfl

private theorem unary_start (b : Bool) (xs ys : Word) (fuel : Nat) :
    atState (afterHeader false b false) xs ys [] fuel =
      atState (if b then 11 else 8) xs (false :: ys) [] (fuel - 1) := by
  cases b <;> simp [afterHeader, push1 7 false 8 rfl, push1 10 false 11 rfl]

private theorem unary_bit (b : Bool) (xs ys : Word) (fuel : Nat) :
    atState (if b then 11 else 8) (true :: xs) ys [] fuel =
      atState (if b then 11 else 8) xs (true :: ys) [] (fuel - 2) := by
  cases b
  · change atState 8 (true :: xs) ys [] fuel = atState 8 xs (true :: ys) [] (fuel - 2)
    rw [pop0 8 34 19 9 rfl]
    simp only [branch, List.tail_cons]
    rw [push1 9 true 8 rfl, Nat.sub_sub]
  · change atState 11 (true :: xs) ys [] fuel = atState 11 xs (true :: ys) [] (fuel - 2)
    rw [pop0 11 34 21 12 rfl]
    simp only [branch, List.tail_cons]
    rw [push1 12 true 11 rfl, Nat.sub_sub]

private theorem unary_run (b : Bool) (n : Nat) (xs ys : Word) (fuel : Nat) :
    atState (if b then 11 else 8) (List.replicate n true ++ false :: xs) ys [] fuel =
      atState (emitState false b false) xs (List.replicate n true ++ ys) []
        (fuel - (2 * n + 1)) := by
  induction n generalizing ys fuel with
  | zero =>
    cases b <;> simp [emitState, pop0 8 34 19 9 rfl, pop0 11 34 21 12 rfl, branch]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, unary_bit, ih]
    rw [← List.replicate_succ, List.replicate_succ', List.append_assoc, List.singleton_append]
    congr 1
    omega

private theorem packet_run {word : Word} (h : Packet word) (xs ys : Word) (fuel : Nat) :
    atState 0 (word ++ xs) ys [] fuel =
      atState 0 xs (word ++ ys) [] (fuel - 2 * word.length) := by
  cases h with
  | plain a b c ok =>
    have head : afterHeader a b c = emitState a b c := by
      rcases ok with rfl | rfl <;> simp [afterHeader]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [read_header, head, emit_header, Nat.sub_sub]
  | unary b n =>
    simp only [List.cons_append, List.append_assoc]
    rw [read_header, unary_start, unary_run, emit_header]
    simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    congr 1
    omega

private theorem scan_run (blocks : List Word) (valid : ∀ b ∈ blocks, Packet b)
    (ys : Word) (fuel : Nat) :
    atState 0 blocks.flatten ys [] fuel =
      atState 0 [] (blocks.reverse.flatten ++ ys) [] (fuel - 2 * blocks.flatten.length) := by
  induction blocks generalizing ys fuel with
  | nil => simp
  | cons b bs ih =>
    have hb : Packet b := valid b (by simp)
    have rest : ∀ c ∈ bs, Packet c := fun c hc => valid c (by simp [hc])
    rw [List.flatten_cons, packet_run hb, ih rest]
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc, List.length_append]
    congr 1
    omega

private theorem transfer12 (xs ys : Word) (fuel : Nat) :
    atState 27 [] xs ys fuel =
      atState 30 [] [] (xs.reverse ++ ys) (fuel - (2 * xs.length + 1)) := by
  induction xs generalizing ys fuel with
  | nil => rw [pop1 27 30 28 29 rfl] <;> rfl
  | cons b xs ih =>
    rw [pop1 27 30 28 29 rfl]
    cases b
    · simp only [branch, List.tail_cons]
      rw [push2 28 false 27 rfl, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      congr 1
      omega
    · simp only [branch, List.tail_cons]
      rw [push2 29 true 27 rfl, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      congr 1
      omega

private theorem transfer20 (xs ys : Word) (fuel : Nat) :
    atState 30 ys [] xs fuel =
      atState 33 (xs.reverse ++ ys) [] [] (fuel - (2 * xs.length + 1)) := by
  induction xs generalizing ys fuel with
  | nil => rw [pop2 30 33 31 32 rfl] <;> rfl
  | cons b xs ih =>
    rw [pop2 30 33 31 32 rfl]
    cases b
    · simp only [branch, List.tail_cons]
      rw [push0 31 false 30 rfl, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      congr 1
      omega
    · simp only [branch, List.tail_cons]
      rw [push0 32 true 30 rfl, ih]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      congr 1
      omega

private theorem reverse_length (blocks : List Word) :
    blocks.reverse.flatten.length = blocks.flatten.length := by
  induction blocks with
  | nil => rfl
  | cons b bs ih => simp [List.reverse_cons, List.flatten_append, ih, Nat.add_comm]

private theorem start_run (xs : Word) (fuel : Nat) :
    runInput turn fuel xs = atState 0 xs [] [] fuel := by
  unfold runInput initial atState
  have eq : (fun j : Fin (turn.stacks + 1) => if j = 0 then xs else []) = slots xs [] [] := by
    funext j
    change Fin 3 at j
    apply slot_cases j <;> rfl
  rw [eq] <;> rfl

private theorem finish (xs : Word) (fuel : Nat) :
    atState 33 xs [] [] fuel =
      if 1 ≤ fuel then some (true, slots xs [] []) else none := by
  cases fuel with
  | zero => rfl
  | succ n =>
    have enough : 1 ≤ n + 1 := by omega
    rw [ite_eq_left enough] <;> rfl

/-- Exact cost and output on complete blocks, including the empty stream. -/
theorem turn_run (blocks : List Word) (valid : ∀ b ∈ blocks, Packet b) (fuel : Nat) :
    runInput turn fuel blocks.flatten =
      if 6 * blocks.flatten.length + 4 ≤ fuel then
        some (true, slots blocks.reverse.flatten [] [])
      else none := by
  rw [start_run, scan_run blocks valid, List.append_nil, pop0 0 27 1 2 rfl]
  simp only [branch, List.tail_nil]
  rw [transfer12, List.append_nil, transfer20, List.append_nil, List.reverse_reverse,
    List.length_reverse, reverse_length, finish]
  split <;> split <;> first | rfl | omega

-- A truncated header and a missing unary terminator take the distinct rejecting exit.
example : (runInput turn 3 [false]).map Prod.fst = some false := rfl
example : (runInput turn 8 [false, true, false, true]).map Prod.fst = some false := rfl

end D5.S0.Rewriting.TypedSKTokenTurn
