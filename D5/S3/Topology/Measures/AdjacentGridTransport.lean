/- GID: D5/S3/Topology/Measures/AdjacentGridTransport
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AdjacentGridTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The cut distance to the adjacent law splits into two tail overshoots and a central imbalance. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

namespace D5.S3.Topology.Measures.AdjacentGridTransport

open Finset

/-- Cumulative mass through the cut immediately to the right of j. -/
def cumulative {n : ℕ} (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i, if i ≤ j then p i else 0

/-- The comparison profile is zero before k, equals 1-t at k, and is one after k.
When k+1 lies on the grid and 0 ≤ t ≤ 1, it is the cumulative mass of the probability
law with weights 1-t at k and t at k+1. -/
def adjacentCut {n : ℕ} (k j : Fin n) (t : ℝ) : ℝ :=
  if j < k then 0 else if j = k then 1-t else 1

private theorem left_row {n : ℕ} (k i : Fin n) (w : ℝ) :
    (∑ j : Fin n, if j < k then (if i ≤ j then w else 0) else 0) =
      ((k.val-i.val : ℕ) : ℝ)*w := by
  calc
    _ = ∑ j ∈ Ico i k, w := by
      have eq : Ico i k = univ.filter (fun j => i ≤ j ∧ j < k) := by ext j; simp
      rw [eq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h₁ : i ≤ j <;> by_cases h₂ : j < k <;> simp [h₁,h₂]
    _ = _ := by simp

private theorem right_row {n : ℕ} (k i : Fin n) (w : ℝ) :
    (∑ j : Fin n, if k < j then (if j < i then w else 0) else 0) =
      ((i.val-k.val-1 : ℕ) : ℝ)*w := by
  calc
    _ = ∑ j ∈ Ioo k i, w := by
      have eq : Ioo k i = univ.filter (fun j => k < j ∧ j < i) := by ext j; simp
      rw [eq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h₁ : k < j <;> by_cases h₂ : j < i <;> simp [h₁,h₂]
    _ = _ := by simp

/-- At any cut, twice the total expected overshoot bounds the sum of absolute cut discrepancies.
The quadratic cost exceeds twice the total expected overshoot by the expected second falling
factorial of the site distance from the adjacent interval. -/
theorem cut_distance_tail_remainder {n : ℕ} (k : Fin n)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (t : ℝ)
    (hmean : ∑ i, (i.val:ℝ)*p i = (k.val:ℝ)+t) :
    let a := ∑ i, ((k.val-i.val : ℕ):ℝ)*p i
    let b := ∑ i, ((i.val-k.val-1 : ℕ):ℝ)*p i
    let d := ∑ j, |cumulative p j - adjacentCut k j t|
    let q := ∑ i, (((i.val:ℝ)-(k.val:ℝ))*((i.val:ℝ)-(k.val:ℝ)-1))*p i
    let s (i : Fin n) := k.val-i.val + (i.val-k.val-1)
    d = a+b+|a-b| ∧ d ≤ 2*(a+b) ∧ 2*(a+b) ≤ q ∧
      q = 2*(a+b) + ∑ i, (s i : ℝ)*((s i : ℝ)-1)*p i := by
  dsimp only
  let a := ∑ i, ((k.val-i.val : ℕ):ℝ)*p i
  let b := ∑ i, ((i.val-k.val-1 : ℕ):ℝ)*p i
  have complement (j : Fin n) : 1-cumulative p j = ∑ i, if j<i then p i else 0 := by
    rw [← hm, cumulative, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : i ≤ j
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  have nonneg (j : Fin n) : 0 ≤ cumulative p j := by
    unfold cumulative
    exact Finset.sum_nonneg fun i _ => by split <;> simp [hp]
  have le_one (j : Fin n) : cumulative p j ≤ 1 := by
    have h : 0 ≤ ∑ i, if j<i then p i else 0 := Finset.sum_nonneg fun i _ => by split <;> simp [hp]
    linarith [complement j]
  have left : (∑ j, if j < k then cumulative p j else 0) = a := by
    unfold cumulative
    simp_rw [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => left_row k i (p i)
  have right : (∑ j, if k < j then 1-cumulative p j else 0) = b := by
    simp_rw [complement, Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => right_row k i (p i)
  have center : cumulative p k - (1-t) = b-a := by
    have id (i : Fin n) :
        (if i ≤ k then p i else 0) + (i.val:ℝ)*p i - ((k.val:ℝ)+1)*p i =
        ((i.val-k.val-1 : ℕ):ℝ)*p i - ((k.val-i.val : ℕ):ℝ)*p i := by
      by_cases h : i ≤ k
      · have hi : i.val ≤ k.val := h
        simp [h, Nat.sub_eq_zero_of_le hi, Nat.cast_sub hi]; ring
      · have hi : k.val < i.val := lt_of_not_ge h
        have hl : 1 ≤ i.val-k.val := by omega
        simp [h, Nat.sub_eq_zero_of_le hi.le, Nat.cast_sub hl, Nat.cast_sub hi.le]; ring
    have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => id i)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hm, hmean] at sum
    change (∑ i, if i≤k then p i else 0) - (1-t) = b-a
    dsimp [a,b]; linarith
  have splitCost : (∑ j, |cumulative p j-adjacentCut k j t|) = a+b+|a-b| := by
    rw [← abs_neg (a-b), neg_sub, ← center]
    rw [← left, ← right]
    have single : (∑ j : Fin n, if j = k then |cumulative p k - (1-t)| else 0) =
        |cumulative p k - (1-t)| := by simp
    rw [← single, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rcases lt_trichotomy j k with hj | rfl | hj
    · simp [adjacentCut,hj,not_lt.mpr hj.le,hj.ne,abs_of_nonneg (nonneg j)]
    · simp [adjacentCut]
    · simp [adjacentCut,hj,not_lt.mpr hj.le,hj.ne',abs_of_nonpos (sub_nonpos.mpr (le_one j))]
  let s (i : Fin n) := k.val-i.val + (i.val-k.val-1)
  have site (i : Fin n) :
      ((i.val:ℝ)-k.val)*((i.val:ℝ)-k.val-1) =
      2*(((k.val-i.val : ℕ):ℝ) + ((i.val-k.val-1 : ℕ):ℝ)) +
        (s i : ℝ)*((s i : ℝ)-1) := by
    by_cases h : i.val ≤ k.val
    · simp [s, Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; ring
    · have hki : k.val < i.val := lt_of_not_ge h
      have one : 1 ≤ i.val-k.val := by omega
      simp [s, Nat.sub_eq_zero_of_le hki.le, Nat.cast_sub hki.le, Nat.cast_sub one]; ring
  have remainder : (∑ i, (((i.val:ℝ)-(k.val:ℝ))*((i.val:ℝ)-(k.val:ℝ)-1))*p i) =
      2*(a+b) + ∑ i, (s i : ℝ)*((s i : ℝ)-1)*p i := by
    dsimp [a,b]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [site i]
    ring
  have residual_nonneg : 0 ≤ ∑ i, (s i : ℝ)*((s i : ℝ)-1)*p i := by
    apply Finset.sum_nonneg
    intro i _
    by_cases h : s i = 0
    · simp [h]
    · have one : (1 : ℝ) ≤ s i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr one)) (hp i)
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hp i)
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hp i)
  refine ⟨splitCost, ?_, ?_, remainder⟩
  · rw [splitCost]
    rcases le_total a b with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · rw [remainder]
    linarith

/-- The adjacent probability law is supported on the two specified grid sites. -/
theorem cut_distance_eq_and_le {n : ℕ} (k : Fin n) (hk : k.val+1 < n)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (t : ℝ) (_ht : t ∈ Set.Icc (0:ℝ) 1)
    (hmean : ∑ i, (i.val:ℝ)*p i = (k.val:ℝ)+t) :
    let a := ∑ i, ((k.val-i.val : ℕ):ℝ)*p i
    let b := ∑ i, ((i.val-k.val-1 : ℕ):ℝ)*p i
    let d := ∑ j, |cumulative p j - adjacentCut k j t|
    d = a+b+|a-b| ∧
      d ≤ ∑ i, (((i.val:ℝ)-(k.val:ℝ))*((i.val:ℝ)-(k.val:ℝ)-1))*p i := by
  have h := cut_distance_tail_remainder
    (⟨k.val, (Nat.lt_succ_self _).trans hk⟩ : Fin n) p hp hm t hmean
  exact ⟨h.1, h.2.1.trans h.2.2.1⟩

end D5.S3.Topology.Measures.AdjacentGridTransport
