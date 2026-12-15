/- GID: D5/S3/Combinatorics/VincularStack/VincularStackCatalan
   generality: G
   mirror-B: D5/B/S3/Combinatorics/VincularStack/VincularStackCatalan
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [D5/S3/Combinatorics/VincularStack/VincularStackBasic]
   utility: none
   digest: The adjacent 1-23 and 2-13 stack has a Catalan sorting class in every size. -/

import D5.S3.Combinatorics.VincularStack.VincularStackBasic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Catalan enumeration for the adjacent 1-23 and 2-13 stack

For the first Catalan entry in Zhao's Table 4, the first stack is a bijection on words,
with inverse obtained by reversing input and output. Splitting the 231-avoiding output
at its maximum then gives the Catalan recurrence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Relation

namespace D5.S3.Combinatorics.VincularStack.VincularStackCatalan

open VincularStackDefs (Contains231)
open VincularStackCuts (separatingCut maximum_cut)

/-- The old stack is read from top to bottom. A new pattern must start with `x`.
    The other two entries come from an adjacent pair of the old stack. -/
def blocksPush (x : ℕ) (stack : List ℕ) : Bool :=
  (stack.zip stack.tail).any fun (y, z) =>
    decide ((x < y ∧ y < z) ∨ (y < x ∧ x < z))

/-- Return the entries popped before pushing `x`, followed by the new stack. -/
def push (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [x])
  | y :: rest =>
      if blocksPush x (y :: rest) then
        let (popped, newStack) := push x rest
        (y :: popped, newStack)
      else
        ([], x :: y :: rest)

def stackSort : List ℕ → List ℕ → List ℕ
  | [], stack => stack
  | x :: input, stack =>
      let (popped, newStack) := push x stack
      popped ++ stackSort input newStack

/-- Detect a classical 231 occurrence whose first entry is `x`. -/
def contains231StartingWith (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: rest =>
      (decide (x < y) && rest.any (fun z => decide (z < x))) ||
        contains231StartingWith x rest

def avoids231 : List ℕ → Bool
  | [] => true
  | x :: rest =>
      !contains231StartingWith x rest && avoids231 rest

def sortableCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
    let input := List.ofFn fun i : Fin n => (π i).val + 1
    avoids231 (stackSort input []) = true).card


private theorem blocksPush_nil (x : ℕ) : blocksPush x [] = false := rfl

private theorem blocksPush_singleton (x y : ℕ) : blocksPush x [y] = false := rfl

private theorem blocksPush_cons_cons (x y z : ℕ) (rest : List ℕ) :
    blocksPush x (y :: z :: rest) =
      (decide ((x < y ∧ y < z) ∨ (y < x ∧ x < z)) || blocksPush x (z :: rest)) := by
  rfl

private theorem blocksPush_mono_cons (x z : ℕ) (s : List ℕ)
    (h : blocksPush x s = true) : blocksPush x (z :: s) = true := by
  cases s with
  | nil => simp [blocksPush_nil] at h
  | cons y tail => simp only [blocksPush_cons_cons, h, Bool.or_true]

private theorem adjacent_pair_swap (x y z : ℕ) :
    ((x < y ∧ y < z) ∨ (y < x ∧ x < z)) ↔
      ((y < x ∧ x < z) ∨ (x < y ∧ y < z)) := or_comm

/-- When dropping the last popped entry makes the push possible, reversing
that push forces a pop of the same newly pushed entry. -/
private theorem blocksPush_swap_when_shrunk (x y : ℕ) (s : List ℕ)
    (hy : blocksPush x (y :: s) = true) (hs : blocksPush x s = false) :
    blocksPush y (x :: s) = true := by
  cases s with
  | nil => simp [blocksPush_singleton] at hy
  | cons z rest =>
      simp only [blocksPush_cons_cons, hs, Bool.or_false, decide_eq_true_eq] at hy
      rw [blocksPush_cons_cons, decide_eq_true (adjacent_pair_swap x y z |>.mp hy),
        Bool.true_or]

/-- The output is stored in reverse order so that a pop adds at the front. -/
structure MachineState where
  emitted : List ℕ
  stack : List ℕ
  pending : List ℕ

def MachineState.reversed (s : MachineState) : MachineState :=
  ⟨s.pending, s.stack, s.emitted⟩

inductive Move : MachineState → MachineState → Prop
  | push (p s t : List ℕ) (x : ℕ) (h : blocksPush x s = false) :
      Move ⟨p, s, x :: t⟩ ⟨p, x :: s, t⟩
  | pop (p s t : List ℕ) (x y : ℕ) (h : blocksPush x (y :: s) = true) :
      Move ⟨p, y :: s, x :: t⟩ ⟨y :: p, s, x :: t⟩
  | flush (p s : List ℕ) (y : ℕ) :
      Move ⟨p, y :: s, []⟩ ⟨y :: p, s, []⟩

def legalStack : List ℕ → Prop
  | [] => True
  | x :: s => blocksPush x s = false ∧ legalStack s

def readyToReverse : List ℕ → List ℕ → List ℕ → Prop
  | y :: _, s, x :: _ => blocksPush y s = true ∨ blocksPush x (y :: s) = true
  | _, _, _ => True

def MachineState.legal (s : MachineState) : Prop :=
  legalStack s.stack ∧ readyToReverse s.emitted s.stack s.pending

private theorem reverse_push_blocks (p s t : List ℕ) (x y : ℕ)
    (hlegal : (MachineState.mk (y :: p) s (x :: t)).legal)
    (hpush : blocksPush x s = false) : blocksPush y (x :: s) = true := by
  rcases hlegal.2 with h | h
  · exact blocksPush_mono_cons y x s h
  · exact blocksPush_swap_when_shrunk x y s h hpush

private theorem Move.reverse_and_preserve {before after : MachineState} (h : Move before after)
    (hlegal : before.legal) :
    Move after.reversed before.reversed ∧ after.legal := by
  cases h with
  | push p s t x hpush =>
    cases p with
    | nil =>
      exact ⟨Move.flush t s x, ⟨⟨hpush, hlegal.1⟩, by simp [readyToReverse]⟩⟩
    | cons y p =>
      have hblocked := reverse_push_blocks p s t x y hlegal hpush
      refine ⟨Move.pop t s p y x hblocked, ⟨⟨hpush, hlegal.1⟩, ?_⟩⟩
      cases t with
      | nil => trivial
      | cons z t => exact Or.inl hblocked
  | pop p s t x y hpop =>
    have hs : blocksPush y s = false ∧ legalStack s := hlegal.1
    exact ⟨Move.push (x :: t) s p y hs.1, ⟨hs.2, Or.inr hpop⟩⟩
  | flush p s y =>
    have hs : blocksPush y s = false ∧ legalStack s := hlegal.1
    exact ⟨Move.push [] s p y hs.1, ⟨hs.2, trivial⟩⟩

abbrev Trace := ReflTransGen Move

def MachineState.finish (s : MachineState) : List ℕ :=
  s.emitted.reverse ++ stackSort s.pending s.stack

private theorem Move.finish_eq {s t : MachineState} (h : Move s t) :
    s.finish = t.finish := by
  cases h with
  | push p s t x hx =>
    cases s with
    | nil => rfl
    | cons a tail => simp [MachineState.finish, stackSort, VincularStackCatalan.push, hx]
  | pop p s t x y hx =>
    cases hp : VincularStackCatalan.push x s with
    | mk popped newStack =>
      simp [MachineState.finish, stackSort, VincularStackCatalan.push, hx, hp, List.append_assoc]
  | flush p s y => simp [MachineState.finish, stackSort, List.append_assoc]

private theorem trace_finish {s t : MachineState} (h : Trace s t) :
    s.finish = t.finish := by
  induction h with
  | refl => rfl
  | tail _ hmove ih => exact ih.trans hmove.finish_eq

private theorem trace_reverse_and_preserve {s t : MachineState} (h : Trace s t)
    (hlegal : s.legal) : Trace t.reversed s.reversed ∧ t.legal := by
  induction h with
  | refl => exact ⟨.refl, hlegal⟩
  | tail _ hmove ih =>
    have last := hmove.reverse_and_preserve ih.2
    exact ⟨(ReflTransGen.single last.1).trans ih.1, last.2⟩

private theorem trace_run (p s t : List ℕ) :
    Trace ⟨p, s, t⟩ ⟨(stackSort t s).reverse ++ p, [], []⟩ := by
  cases t with
  | nil =>
    cases s with
    | nil => exact .refl
    | cons y s =>
      have rest := trace_run (y :: p) s []
      have step := ReflTransGen.single (Move.flush p s y)
      simpa [stackSort, List.append_assoc] using step.trans rest
  | cons x t =>
    cases s with
    | nil =>
      have rest := trace_run p [x] t
      exact (ReflTransGen.single (Move.push p [] t x (blocksPush_nil x))).trans rest
    | cons y s =>
      by_cases h : blocksPush x (y :: s) = true
      · have rest := trace_run (y :: p) s (x :: t)
        have step := ReflTransGen.single (Move.pop p s t x y h)
        cases hp : VincularStackCatalan.push x s with
        | mk popped newStack =>
          simpa [stackSort, push, h, hp, List.append_assoc] using step.trans rest
      · have hf : blocksPush x (y :: s) = false := Bool.eq_false_iff.mpr h
        have rest := trace_run p (x :: y :: s) t
        have step := ReflTransGen.single (Move.push p (y :: s) t x hf)
        simpa [stackSort, push, hf] using step.trans rest
termination_by (t.length, s.length)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)

private theorem stackSort_reverse_stackSort (l : List ℕ) :
    stackSort (stackSort l []).reverse [] = l.reverse := by
  have hRun := trace_run [] [] l
  have hLegal : (MachineState.mk [] [] l).legal := ⟨trivial, trivial⟩
  have hfinish := trace_finish (trace_reverse_and_preserve hRun hLegal).1
  simpa [MachineState.reversed, MachineState.finish, stackSort] using hfinish

def MachineState.contents (s : MachineState) : Multiset ℕ :=
  (s.emitted : Multiset ℕ) + (s.stack : Multiset ℕ) + (s.pending : Multiset ℕ)

private theorem coe_cons_as_add (a : ℕ) (l : List ℕ) :
    ((a :: l : List ℕ) : Multiset ℕ) = {a} + (l : Multiset ℕ) :=
  (Multiset.singleton_add a (l : Multiset ℕ)).symm

private theorem Move.contents_eq {s t : MachineState} (h : Move s t) :
    s.contents = t.contents := by
  cases h <;> simp only [MachineState.contents, coe_cons_as_add,
    Multiset.coe_nil, add_zero] <;> ac_rfl

private theorem trace_contents {s t : MachineState} (h : Trace s t) :
    s.contents = t.contents := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.contents_eq

private theorem stackSort_perm (l : List ℕ) : (stackSort l []).Perm l := by
  have he := trace_contents (trace_run [] [] l)
  have hp : (l : Multiset ℕ) = ((stackSort l []).reverse : Multiset ℕ) := by
    simpa [MachineState.contents] using he
  have hperm : l.Perm (stackSort l []).reverse := Quotient.exact hp
  exact (List.reverse_perm _).symm.trans hperm.symm

def sortListEquiv : List ℕ ≃ List ℕ where
  toFun l := stackSort l []
  invFun l := (stackSort l.reverse []).reverse
  left_inv l := by
    change (stackSort (stackSort l []).reverse []).reverse = l
    rw [stackSort_reverse_stackSort, List.reverse_reverse]
  right_inv l := by
    simpa only [List.reverse_reverse] using stackSort_reverse_stackSort l.reverse

def standardWord (n : ℕ) : List ℕ := List.ofFn (fun i : Fin n => i.val + 1)

def PermutationWord (n : ℕ) := {l : List ℕ // l.Perm (standardWord n)}

def permutationWord {n : ℕ} (p : Equiv.Perm (Fin n)) : PermutationWord n :=
  ⟨List.ofFn (fun i : Fin n => (p i).val + 1), p.ofFn_comp_perm (fun i => i.val + 1)⟩

private theorem standardWord_nodup (n : ℕ) : (standardWord n).Nodup :=
  List.nodup_ofFn_ofInjective (fun _ _ h => Fin.ext (Nat.add_right_cancel h))

private theorem standardWord_mem (n x : ℕ) : x ∈ standardWord n ↔ 0 < x ∧ x ≤ n := by
  simp only [standardWord, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    omega
  · intro h
    exact ⟨⟨x - 1, by omega⟩, by simp; omega⟩

private theorem permutationWord_injective (n : ℕ) :
    Function.Injective (@permutationWord n) := by
  intro p q h
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hl := congrArg (fun a : PermutationWord n => a.val) h
  have hh := congrFun (List.ofFn_inj.mp hl) i
  exact Nat.add_right_cancel hh

private theorem permutationWord_surjective (n : ℕ) :
    Function.Surjective (@permutationWord n) := by
  intro word
  have len : word.val.length = n := word.2.length_eq.trans List.length_ofFn
  have nodup : word.val.Nodup := word.2.nodup_iff.mpr (standardWord_nodup n)
  let e₁ := nodup.getEquiv word.val
  let e₂ : {k : ℕ // k ∈ word.val} ≃ Fin n := {
    toFun k := ⟨k.val - 1, by
      have hk := (standardWord_mem n k.val).mp (word.2.mem_iff.mp k.2)
      omega⟩
    invFun i := ⟨i.val + 1, word.2.mem_iff.mpr ((standardWord_mem n _).mpr
      ⟨by omega, Nat.succ_le_of_lt i.isLt⟩)⟩
    left_inv k := by
      apply Subtype.ext
      have hk := (standardWord_mem n k.val).mp (word.2.mem_iff.mp k.2)
      change k.val - 1 + 1 = k.val
      omega
    right_inv _ := Fin.ext (Nat.add_sub_cancel _ 1) }
  let p := (finCongr len.symm).trans (e₁.trans e₂)
  refine ⟨p, Subtype.ext ?_⟩
  change List.ofFn (fun i : Fin n => (p i).val + 1) = word.val
  apply List.ext_getElem
  · simp [len]
  · intro i hi hj
    simp only [List.getElem_ofFn]
    change word.val[i] - 1 + 1 = word.val[i]
    have hm := List.getElem_mem hj
    have hh := (standardWord_mem n _).mp (word.2.mem_iff.mp hm)
    omega

noncomputable def permutationWordEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ PermutationWord n :=
  Equiv.ofBijective permutationWord ⟨permutationWord_injective n, permutationWord_surjective n⟩

def sortPermutationWord (n : ℕ) : PermutationWord n ≃ PermutationWord n :=
  Equiv.subtypeEquiv sortListEquiv (fun l => by
    change l.Perm (standardWord n) ↔ (stackSort l []).Perm (standardWord n)
    exact ⟨fun h => (stackSort_perm l).trans h, fun h => (stackSort_perm l).symm.trans h⟩)

def AvoidingWord (n : ℕ) := {w : PermutationWord n // avoids231 w.val = true}

private theorem sortableCount_eq_avoidingWords (n : ℕ) :
    sortableCount n = Nat.card (AvoidingWord n) := by
  classical
  let e := (permutationWordEquiv n).trans (sortPermutationWord n)
  let f : Equiv.Perm (Fin n) → Bool := fun p =>
    avoids231 (stackSort (List.ofFn fun i : Fin n => (p i).val + 1) [])
  change ((univ : Finset (Equiv.Perm (Fin n))).filter fun p => f p = true).card = _
  let matching := (univ : Finset (Equiv.Perm (Fin n))).filter (fun p => f p = true)
  change matching.card = _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let i : ↥matching ≃ {p : Equiv.Perm (Fin n) // f p = true} :=
    Equiv.subtypeEquivRight (fun p => by simp [matching])
  let j : {p : Equiv.Perm (Fin n) // f p = true} ≃ AvoidingWord n :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  exact Nat.card_congr (i.trans j)

private theorem headContains_iff_indices (x : ℕ) (w : List ℕ) :
    contains231StartingWith x w = true ↔
      ∃ j k, j < k ∧ k < w.length ∧ x < w.getD j 0 ∧ w.getD k 0 < x := by
  induction w with
  | nil => simp [contains231StartingWith]
  | cons y w ih =>
      simp only [contains231StartingWith, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true, ih]
      constructor
      · rintro (⟨hxy, z, hz, hzx⟩ | ⟨j, k, hjk, hk, hj, hz⟩)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
          exact ⟨0, k + 1, by omega, by simp [hk], by simpa using hxy,
            by rw [List.getD_cons_succ, List.getD_eq_getElem _ 0 hk]; exact hzx⟩
        · exact ⟨j + 1, k + 1, by omega, by simp [hk],
            by simpa [List.getD_cons_succ] using hj,
            by simpa [List.getD_cons_succ] using hz⟩
      · rintro ⟨j, k, hjk, hk, hj, hz⟩
        cases k with
        | zero => omega
        | succ k =>
            have hkw : k < w.length := by simpa using hk
            rw [List.getD_cons_succ] at hz
            cases j with
            | zero =>
                exact Or.inl ⟨by simpa using hj, w.getD k 0,
                  by rw [List.getD_eq_getElem _ 0 hkw]; exact List.getElem_mem hkw, hz⟩
            | succ j =>
                exact Or.inr ⟨j, k, by omega, hkw,
                  by simpa [List.getD_cons_succ] using hj, hz⟩

private theorem contains231_cons (x : ℕ) (w : List ℕ) :
    Contains231 (x :: w) ↔ contains231StartingWith x w = true ∨ Contains231 w := by
  rw [headContains_iff_indices]
  unfold Contains231
  constructor
  · rintro ⟨i, j, k, hij, hjk, hk, hki, hji⟩
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        have hw : k < w.length := by simpa using hk
        cases i with
        | zero =>
          exact Or.inl ⟨j, k, by omega, hw,
            by simpa [List.getD_cons_succ] using hji, by simpa [List.getD_cons_succ] using hki⟩
        | succ i =>
          exact Or.inr ⟨i, j, k, by omega, by omega, hw,
            by simpa [List.getD_cons_succ] using hki, by simpa [List.getD_cons_succ] using hji⟩
  · rintro (⟨j, k, hjk, hk, hj, hz⟩ | ⟨i, j, k, hij, hjk, hk, hki, hji⟩)
    · exact ⟨0, j + 1, k + 1, by omega, by omega, by simp [hk],
        by simpa [List.getD_cons_succ] using hz, by simpa [List.getD_cons_succ] using hj⟩
    · exact ⟨i + 1, j + 1, k + 1, by omega, by omega, by simp [hk],
        by simpa [List.getD_cons_succ] using hki, by simpa [List.getD_cons_succ] using hji⟩

private theorem avoids231_iff_not_contains231 (w : List ℕ) :
    avoids231 w = true ↔ ¬ Contains231 w := by
  induction w with
  | nil => simp [avoids231, Contains231]
  | cons x w ih =>
    rw [contains231_cons, not_or, avoids231, Bool.and_eq_true, ih]
    simp

private theorem head_contains_append (x : ℕ) (left right : List ℕ)
    (hbound : ∀ y ∈ right, x ≤ y) :
    contains231StartingWith x (left ++ right) = contains231StartingWith x left := by
  have hright (tail : List ℕ) (hs : tail.Sublist right) :
      tail.any (fun y => decide (y < x)) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨y, hy, hlt⟩ := List.any_eq_true.mp ht
    exact (of_decide_eq_true hlt : y < x).not_ge (hbound y (hs.mem hy))
  have hstart (tail : List ℕ) (hs : tail.Sublist right) :
      contains231StartingWith x tail = false := by
    induction tail with
    | nil => rfl
    | cons y tail ih =>
        have ht := (List.sublist_cons_self y tail).trans hs
        simp [contains231StartingWith, hright tail ht, ih ht]
  induction left with
  | nil => exact hstart right (List.Sublist.refl _)
  | cons y left ih =>
      simp [contains231StartingWith, List.any_append, hright right (List.Sublist.refl _), ih]

private theorem avoids231_append_of_separated {u v : List ℕ}
    (hcross : ∀ x ∈ u, ∀ z ∈ v, x ≤ z) :
    avoids231 (u ++ v) = (avoids231 u && avoids231 v) := by
  induction u with
  | nil => simp [avoids231]
  | cons x u ih =>
      have hx := hcross x (List.mem_cons_self)
      have hu := ih (fun y hy => hcross y (List.mem_cons_of_mem _ hy))
      simp [avoids231, head_contains_append x u v hx, hu, Bool.and_assoc]

private theorem avoids231_split_at_maximum {u v : List ℕ} {m : ℕ}
    (hmax : ∀ x ∈ u ++ v, x < m) (hnodup : (u ++ m :: v).Nodup) :
    avoids231 (u ++ m :: v) = true ↔
      avoids231 u = true ∧ avoids231 v = true ∧ ∀ x ∈ u, ∀ z ∈ v, x < z := by
  have hdrop : (u ++ v).Nodup := hnodup.sublist ((List.sublist_cons_self m v).append_left u)
  have hcut : separatingCut (u ++ v) u.length ↔ ∀ x ∈ u, ∀ z ∈ v, x < z := by
    unfold separatingCut
    rw [List.take_append_length, List.drop_append_length]
  rw [avoids231_iff_not_contains231, maximum_cut u v m hdrop hmax, hcut,
    ← avoids231_iff_not_contains231]
  constructor
  · rintro ⟨ha, hsep⟩
    rw [avoids231_append_of_separated (fun x hx z hz => (hsep x hx z hz).le),
      Bool.and_eq_true] at ha
    exact ⟨ha.1, ha.2, hsep⟩
  · rintro ⟨hu, hv, hsep⟩
    exact ⟨by rw [avoids231_append_of_separated (fun x hx z hz => (hsep x hx z hz).le),
      hu, hv]; rfl, hsep⟩

@[simp] private theorem standardWord_length (n : ℕ) : (standardWord n).length = n :=
  List.length_ofFn

private theorem standardWord_split (k j : ℕ) :
    standardWord (k + j) = standardWord k ++ (standardWord j).map (k + ·) := by
  unfold standardWord
  rw [List.ofFn_add]
  simp only [List.map_ofFn, Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]
  rfl

private theorem standardWord_succ (n : ℕ) :
    standardWord (n + 1) = standardWord n ++ [n + 1] := by
  rw [standardWord_split]
  rfl

private theorem standardWord_sorted (n : ℕ) : (standardWord n).Pairwise (· ≤ ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt
  simp only [standardWord, List.getElem_ofFn]
  omega

private theorem perm_drop_maximum {u v : List ℕ} {n : ℕ}
    (h : (u ++ (n + 1) :: v).Perm (standardWord (n + 1))) :
    (u ++ v).Perm (standardWord n) := by
  rw [standardWord_succ] at h
  apply List.Perm.cons_inv (a := n + 1)
  exact List.perm_middle.symm.trans (h.trans (List.perm_append_singleton (n + 1) (standardWord n)))

private theorem perm_split_separated {u v : List ℕ}
    (h : (u ++ v).Perm (standardWord (u.length + v.length)))
    (hsep : ∀ a ∈ u, ∀ b ∈ v, a ≤ b) :
    u.Perm (standardWord u.length) ∧
      v.Perm ((standardWord v.length).map (u.length + ·)) := by
  let sorted (w : List ℕ) := w.mergeSort (fun a b => decide (a ≤ b))
  have hs (w : List ℕ) : (sorted w).Perm w := List.mergeSort_perm _ _
  have hle (w : List ℕ) : (sorted w).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have hab : (sorted u ++ sorted v).Pairwise (· ≤ ·) := by
    apply List.pairwise_append.mpr
    exact ⟨hle u, hle v, fun a ha b hb => hsep a ((hs u).mem_iff.mp ha) b ((hs v).mem_iff.mp hb)⟩
  have hnorm : sorted u ++ sorted v =
      standardWord u.length ++ (standardWord v.length).map (u.length + ·) := by
    rw [← standardWord_split]
    exact ((hs u |>.append (hs v)).trans h).eq_of_pairwise' hab (standardWord_sorted _)
  have hlen : (sorted u).length = u.length := (hs u).length_eq
  have htake : sorted u = standardWord u.length := by
    have he := congrArg (List.take u.length) hnorm
    nth_rewrite 1 [← hlen] at he
    rw [List.take_append_length] at he
    simpa [List.take_append_of_le_length] using he
  have hdrop : sorted v = (standardWord v.length).map (u.length + ·) := by
    have he := congrArg (List.drop u.length) hnorm
    nth_rewrite 1 [← hlen] at he
    rw [List.drop_append_length] at he
    have hd := List.drop_append_length (l₁ := standardWord u.length)
      (l₂ := (standardWord v.length).map (u.length + ·))
    rw [standardWord_length] at hd
    exact he.trans hd
  exact ⟨(hs u).symm.trans (List.Perm.of_eq htake), (hs v).symm.trans (List.Perm.of_eq hdrop)⟩

private theorem contains231StartingWith_map_add (k x : ℕ) (w : List ℕ) :
    contains231StartingWith (k + x) (w.map (k + ·)) = contains231StartingWith x w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      simp [contains231StartingWith, List.any_map, Function.comp_def, ih]

private theorem avoids231_map_add (k : ℕ) (w : List ℕ) :
    avoids231 (w.map (k + ·)) = avoids231 w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [avoids231, contains231StartingWith_map_add, ih]

private theorem PermutationWord.length_eq {n : ℕ} (w : PermutationWord n) :
    w.val.length = n := w.property.length_eq.trans (standardWord_length n)

private theorem PermutationWord.mem_iff {n x : ℕ} (w : PermutationWord n) :
    x ∈ w.val ↔ 0 < x ∧ x ≤ n :=
  w.property.mem_iff.trans (standardWord_mem n x)

private theorem perm_add_maximum {u v : List ℕ} {n : ℕ}
    (h : (u ++ v).Perm (standardWord n)) :
    (u ++ (n + 1) :: v).Perm (standardWord (n + 1)) := by
  rw [standardWord_succ]
  exact List.perm_middle.trans ((h.cons _).trans (List.perm_append_singleton _ _).symm)

def AvoidingSplit (n : ℕ) :=
  Σ k : Fin (n + 1), AvoidingWord k.val × AvoidingWord (n - k.val)

def joinAvoiding (n : ℕ) : AvoidingSplit n → AvoidingWord (n + 1)
  | ⟨k, a, b⟩ => by
    let u := a.val.val
    let v := b.val.val.map (k.val + ·)
    have hk : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
    have hperm : (u ++ v).Perm (standardWord n) := by
      rw [← hk, standardWord_split]
      exact a.val.property.append (b.val.property.map (k.val + ·))
    have joined := perm_add_maximum hperm
    refine ⟨⟨u ++ (n + 1) :: v, joined⟩, ?_⟩
    have hmax : ∀ x ∈ u ++ v, x < n + 1 := fun x hx =>
      Nat.lt_succ_of_le ((standardWord_mem n x).mp (hperm.mem_iff.mp hx)).2
    apply (avoids231_split_at_maximum hmax (joined.nodup_iff.mpr (standardWord_nodup _))).mpr
    refine ⟨a.property, (avoids231_map_add k.val b.val.val).trans b.property, ?_⟩
    intro x hx z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    have hl := (a.val.mem_iff.mp hx).2
    have hr := (b.val.mem_iff.mp hy).1
    omega

private theorem joinAvoiding_word (n : ℕ) (k : Fin (n + 1)) (a : AvoidingWord k.val)
    (b : AvoidingWord (n - k.val)) :
    (joinAvoiding n ⟨k, a, b⟩).val.val = a.val.val ++ (n + 1) :: b.val.val.map (k.val + ·) := rfl

private theorem joinAvoiding_idxOf (n : ℕ) (k : Fin (n + 1)) (a : AvoidingWord k.val)
    (b : AvoidingWord (n - k.val)) :
    (joinAvoiding n ⟨k, a, b⟩).val.val.idxOf (n + 1) = k.val := by
  rw [joinAvoiding_word, List.idxOf_append_of_notMem]
  · simp [a.val.length_eq]
  · intro h
    have hle := (a.val.mem_iff.mp h).2
    have hk := k.isLt
    omega

private theorem joinAvoiding_injective (n : ℕ) : Function.Injective (joinAvoiding n) := by
  rintro ⟨k, a, b⟩ ⟨j, c, d⟩ h
  have hidx := congrArg (fun w : AvoidingWord (n + 1) => w.val.val.idxOf (n + 1)) h
  simp only [joinAvoiding_idxOf] at hidx
  have hkj : k = j := Fin.ext hidx
  subst j
  have hw := congrArg (fun w : AvoidingWord (n + 1) => w.val.val) h
  simp only [joinAvoiding_word] at hw
  have htake := congrArg (List.take k.val) hw
  have hab : a = c := by
    apply Subtype.ext
    apply Subtype.ext
    simpa [List.take_append_of_le_length, a.val.length_eq, c.val.length_eq] using htake
  subst c
  have hright := List.append_cancel_left hw
  have hb : b = d := by
    apply Subtype.ext
    apply Subtype.ext
    exact List.map_injective_iff.mpr (fun _ _ h' => Nat.add_left_cancel h') (List.cons.inj hright).2
  subst d
  rfl

private theorem joinAvoiding_surjective (n : ℕ) : Function.Surjective (joinAvoiding n) := by
  intro w
  have hm : n + 1 ∈ w.val.val := w.val.mem_iff.mpr ⟨by omega, le_rfl⟩
  obtain ⟨u, v, hw⟩ := List.append_of_mem hm
  have plen := w.val.length_eq
  rw [hw, List.length_append, List.length_cons] at plen
  let k : Fin (n + 1) := ⟨u.length, by omega⟩
  have hvlen : v.length = n - k.val := by change v.length = n - u.length; omega
  have huvl : u.length + v.length = n := by omega
  have hp : (u ++ (n + 1) :: v).Perm (standardWord (n + 1)) := hw ▸ w.val.property
  have hd := perm_drop_maximum hp
  have hmax : ∀ x ∈ u ++ v, x < n + 1 :=
    fun x hx => Nat.lt_succ_of_le ((standardWord_mem n x).mp (hd.mem_iff.mp hx)).2
  have ha : avoids231 (u ++ (n + 1) :: v) = true := hw ▸ w.property
  obtain ⟨hu, hv, hsep⟩ :=
    (avoids231_split_at_maximum hmax (hp.nodup_iff.mpr (standardWord_nodup _))).mp ha
  obtain ⟨hpu, hpv⟩ := perm_split_separated (huvl ▸ hd)
    (fun x hx z hz => (hsep x hx z hz).le)
  let right := v.map (· - k.val)
  have hright : right.Perm (standardWord (n - k.val)) := by
    have h := hpv.map (· - k.val)
    rw [List.map_map] at h
    simpa [right, hvlen, k, Function.comp_def] using h
  have hrestore : right.map (k.val + ·) = v := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id v]
    apply List.map_congr_left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hpv.mem_iff.mp hx)
    simp [k]
  have hr : avoids231 right = true := by
    rw [← avoids231_map_add k.val, hrestore]
    exact hv
  let a : AvoidingWord k.val := ⟨⟨u, hpu⟩, hu⟩
  let b : AvoidingWord (n - k.val) := ⟨⟨right, hright⟩, hr⟩
  refine ⟨⟨k, a, b⟩, Subtype.ext (Subtype.ext ?_)⟩
  rw [joinAvoiding_word]
  change u ++ (n + 1) :: right.map (k.val + ·) = w.val.val
  rw [hrestore, hw]

noncomputable def avoidingSplitEquiv (n : ℕ) : AvoidingSplit n ≃ AvoidingWord (n + 1) :=
  Equiv.ofBijective (joinAvoiding n) ⟨joinAvoiding_injective n, joinAvoiding_surjective n⟩

private theorem avoidingCard_zero : Nat.card (AvoidingWord 0) = 1 := by
  let empty : AvoidingWord 0 := ⟨⟨[], .refl _⟩, rfl⟩
  have : Unique (AvoidingWord 0) := {
    default := empty
    uniq w := by
      apply Subtype.ext
      apply Subtype.ext
      exact List.length_eq_zero_iff.mp w.val.length_eq }
  exact Nat.card_unique

private theorem avoidingCard_succ (n : ℕ) :
    Nat.card (AvoidingWord (n + 1)) =
      ∑ k : Fin (n + 1), Nat.card (AvoidingWord k.val) * Nat.card (AvoidingWord (n - k.val)) := by
  have (j : ℕ) : Finite (PermutationWord j) :=
    Finite.of_equiv (Equiv.Perm (Fin j)) (permutationWordEquiv j)
  have (j : ℕ) : Finite (AvoidingWord j) := Subtype.finite
  rw [← Nat.card_congr (avoidingSplitEquiv n)]
  exact Nat.card_sigma.trans (Finset.sum_congr rfl (fun _ _ => Nat.card_prod _ _))

private theorem avoidingCard_eq_catalan (n : ℕ) : Nat.card (AvoidingWord n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simpa using avoidingCard_zero
      | succ n =>
          rw [avoidingCard_succ, catalan_succ]
          apply Finset.sum_congr rfl
          intro k _
          have hlt : n - k.val < n + 1 := (Nat.sub_le _ _).trans_lt (Nat.lt_succ_self n)
          rw [ih k.val k.isLt, ih (n - k.val) hlt]

theorem result (n : ℕ) : sortableCount n = catalan n :=
  (sortableCount_eq_avoidingWords n).trans (avoidingCard_eq_catalan n)

end D5.S3.Combinatorics.VincularStack.VincularStackCatalan
