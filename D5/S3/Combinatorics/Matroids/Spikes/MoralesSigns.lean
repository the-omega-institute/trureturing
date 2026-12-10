/- GID: D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Spikes/MoralesSigns
   mirror-E: none(waiver:algebraic-inference)
   anchors: []
   utility: none
   digest: The six-leg sign rule extends to an alternating function on endpoint lists. -/

import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

namespace Morales

abbrev Endpoint := Fin 12

def ground : List Endpoint := List.finRange 12

def choices (n : ℕ) : List (List Endpoint) := ground.sublistsLen n

def increasing (l : List Endpoint) := l.Pairwise (· < ·)

theorem increasing_mem_choices {l : List Endpoint} {n : ℕ}
    (hl : increasing l) (hn : l.length = n) : l ∈ choices n := by
  apply List.mem_sublistsLen.mpr
  refine ⟨?_, hn⟩
  have hg : ground.Pairwise (· < ·) := by decide
  exact List.sublist_of_subperm_of_pairwise
    ((hl.sortedLT.nodup).subperm (fun e _ => List.mem_finRange e)) hl hg

def sorted (l : List Endpoint) := l.insertionSort (· ≤ ·)

theorem sorted_perm (l : List Endpoint) : (sorted l).Perm l :=
  List.perm_insertionSort _ _

theorem sorted_increasing {l : List Endpoint} (h : l.Nodup) : increasing (sorted l) :=
  (List.sortedLE_insertionSort (l := l)).sortedLT_of_nodup ((sorted_perm l).nodup_iff.mpr h) |>.pairwise

theorem sorted_eq_of_perm {l r : List Endpoint} (h : l.Perm r) : sorted l = sorted r :=
  List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
    ((sorted_perm l).trans (h.trans (sorted_perm r).symm))

def leg (e : Endpoint) : ℕ := e.val / 2

def beta (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

def bLegs (l : List Endpoint) : List ℕ :=
  (l.filter (fun e => e.val % 2 = 1)).map leg

def mask (legs : List ℕ) : ℕ := (legs.map (fun i => 2 ^ i)).sum

def zeroMask (k : ℕ) : Bool := k == 0 || k == 15 || k == 51 || k == 60

def sign (x : ℤ) : ℤ := if x > 0 then 1 else if x < 0 then -1 else 0

def parity (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

theorem parity_add (n m : ℕ) : parity (n + m) = parity n * parity m := by
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hn with hn | hn <;> rcases hm with hm | hm <;>
    simp [parity, Nat.add_mod n m 2, hn, hm]

theorem parity_succ (n : ℕ) : parity (n + 1) = -parity n := by
  rw [parity_add]
  change parity n * (-1) = -parity n
  simp

/-- The index of the second entry of the first doubled leg, if any. -/
def doubled : List Endpoint → ℕ → Option (ℕ × ℕ)
  | x :: y :: rest, i => if leg x = leg y then some (i, leg y) else doubled (y :: rest) (i+1)
  | _, _ => none

/-- Morales's signs on increasing six-tuples, with the balanced nonzero-mask
transversals relaxed to positive signs. -/
def orderedSign (l : List Endpoint) : ℤ :=
  let legs := (l.map leg).eraseDups
  if legs.length = 6 then
    let bs := bLegs l
    if zeroMask (mask bs) then 0
    else
      let s := sign (bs.map beta).sum
      if s = 0 then 1 else s
  else if legs.length = 5 then
    match (List.range 6).find? (fun i => !legs.contains i), doubled l 1 with
    | some m, some (j, k) => parity (j + m) * beta k
    | _, _ => 0
  else 0

def inversions : List Endpoint → ℕ
  | [] => 0
  | e :: l => (l.countP (fun x => x < e)) + inversions l

def chiList (l : List Endpoint) : ℤ :=
  if l.Nodup then parity (inversions l) * orderedSign (sorted l) else 0

def chi (x : Fin 6 → Endpoint) : ℤ := chiList (List.ofFn x)

theorem inv_zero_of_increasing {l : List Endpoint} (h : increasing l) :
    inversions l = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp h
    rw [inversions, ih ht, Nat.add_zero, List.countP_eq_zero]
    exact fun x hx => fun hxlt => (not_lt_of_ge (hh x hx).le) (of_decide_eq_true hxlt)

theorem chi_of_increasing {l : List Endpoint} (h : increasing l) :
    chiList l = orderedSign l := by
  have hn : l.Nodup := h.sortedLT.nodup
  have hs : sorted l = l :=
    List.Perm.eq_of_sortedLE List.sortedLE_insertionSort h.sortedLT.sortedLE (sorted_perm l)
  simp [chiList, hn, hs, inv_zero_of_increasing h, parity]

theorem chi_repeated {l : List Endpoint} (h : ¬l.Nodup) : chiList l = 0 :=
  ite_eq_right h

private theorem inv_adjacent (p : List Endpoint) (a b : Endpoint) (l : List Endpoint)
    (h : a ≠ b) :
    inversions (p ++ a :: b :: l) + (if a < b then 1 else 0) =
      inversions (p ++ b :: a :: l) + (if b < a then 1 else 0) := by
  induction p with
  | nil =>
    simp only [List.nil_append, inversions, List.countP_cons, decide_eq_true_eq]
    rcases lt_or_gt_of_ne h with hab | hba
    · simp only [hab, ite_true, not_lt_of_ge hab.le, ite_false]
      omega
    · simp only [hba, ite_true, not_lt_of_ge hba.le, ite_false]
      omega
  | cons e p ih =>
    simp only [List.cons_append, inversions]
    have hp := (List.Perm.swap b a l).append_left p
    have hc := hp.countP_eq (fun x => decide (x < e))
    omega

theorem chi_adjacent (p : List Endpoint) (a b : Endpoint) (l : List Endpoint) :
    chiList (p ++ a :: b :: l) = -chiList (p ++ b :: a :: l) := by
  have pp := (List.Perm.swap b a l).append_left p
  by_cases hh : (p ++ a :: b :: l).Nodup
  · have hr := pp.nodup_iff.mp hh
    have hne : a ≠ b := by
      intro he
      subst b
      have hd := (List.nodup_append.mp hh).2.1
      simpa using (List.nodup_cons.mp hd).1
    have hi := inv_adjacent p a b l hne
    have hp : parity (inversions (p ++ a :: b :: l)) =
        -parity (inversions (p ++ b :: a :: l)) := by
      rcases lt_or_gt_of_ne hne with hab | hba
      · simp only [hab, ite_true, not_lt_of_ge hab.le, ite_false, Nat.add_zero] at hi
        rw [← hi, parity_succ, neg_neg]
      · simp only [hba, ite_true, not_lt_of_ge hba.le, ite_false, Nat.add_zero] at hi
        rw [hi, parity_succ]
    simp [chiList, hh, hr, sorted_eq_of_perm pp, hp]
  · have hr : ¬(p ++ b :: a :: l).Nodup := fun h => hh (pp.nodup_iff.mpr h)
    simp [chiList, hh, hr]

end Morales
