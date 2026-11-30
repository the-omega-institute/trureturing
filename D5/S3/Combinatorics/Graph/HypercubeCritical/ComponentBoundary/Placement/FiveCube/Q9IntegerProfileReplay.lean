/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9IntegerProfileReplay
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact integer splits and sparse linear combinations refute transverse occupancy profiles. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Ring

/-! Kernel verification of sparse linear contradictions over integer profiles. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay

open Finset
open scoped BigOperators

structure Row (n : ℕ) where
  terms : List (Fin n × ℤ)
  rhs : ℤ

private def coefficient {n : ℕ} (terms : List (Fin n × ℤ)) (i : Fin n) : ℤ :=
  (terms.map (fun term => if term.1 = i then term.2 else 0)).sum

def lhs {n : ℕ} (x : Fin n → ℤ) (row : Row n) : ℤ :=
  (row.terms.map (fun term => term.2 * x term.1)).sum

private theorem lhs_eq_sum {n : ℕ} (x : Fin n → ℤ) (row : Row n) :
    lhs x row = ∑ i : Fin n, coefficient row.terms i * x i := by
  rcases row with ⟨terms, _⟩
  induction terms with
  | nil => simp [lhs, coefficient]
  | cons term rest ih =>
    rcases term with ⟨j, a⟩
    simp only [lhs, coefficient, List.map_cons, List.sum_cons, add_mul, sum_add_distrib] at *
    rw [← ih]
    congr 1
    simp [ite_mul]

private abbrev WeightedRows (n : ℕ) := List (ℕ × Row n)

private def combinationCoeffs {n : ℕ} (rows : WeightedRows n) (i : Fin n) : ℤ :=
  (rows.map (fun row => (row.1 : ℤ) * coefficient row.2.terms i)).sum

private def combinationRhs {n : ℕ} (rows : WeightedRows n) : ℤ :=
  (rows.map (fun row => (row.1 : ℤ) * row.2.rhs)).sum

private theorem combine_le {n : ℕ} (x : Fin n → ℤ) (rows : WeightedRows n)
    (h : ∀ row ∈ rows, lhs x row.2 ≤ row.2.rhs) :
    (∑ i : Fin n, combinationCoeffs rows i * x i) ≤ combinationRhs rows := by
  induction rows with
  | nil => simp [combinationCoeffs, combinationRhs]
  | cons row rest ih =>
    have hr := h row (List.mem_cons_self ..)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have hmul := mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg row.1)
    rw [lhs_eq_sum, mul_sum] at hmul
    simp only [combinationCoeffs, combinationRhs, List.map_cons, List.sum_cons, add_mul,
      sum_add_distrib]
    simp only [combinationCoeffs, combinationRhs] at ht
    simpa only [mul_assoc] using add_le_add hmul ht

private def weightedTerms {n : ℕ} (rows : WeightedRows n) : List (Fin n × ℤ) :=
  rows.flatMap fun row => row.2.terms.map fun t => (t.1, (row.1 : ℤ) * t.2)

private theorem coefficient_append {n : ℕ} (terms other : List (Fin n × ℤ)) (i : Fin n) :
    coefficient (terms ++ other) i = coefficient terms i + coefficient other i := by
  simp [coefficient]

private theorem scaled_coefficient {n : ℕ} (terms : List (Fin n × ℤ)) (k : ℤ) (i : Fin n) :
    coefficient (terms.map fun t => (t.1, k * t.2)) i = k * coefficient terms i := by
  induction terms with
  | nil => simp [coefficient]
  | cons t ts ih =>
    by_cases h : t.1 = i <;>
      simp [coefficient, h, mul_add] at ih ⊢ <;> rw [ih]

private theorem flat_coefficient {n : ℕ} (rows : WeightedRows n) (i : Fin n) :
    coefficient (weightedTerms rows) i = combinationCoeffs rows i := by
  induction rows with
  | nil => simp [weightedTerms, coefficient, combinationCoeffs]
  | cons row rest ih =>
    simp only [weightedTerms, List.flatMap_cons] at ih ⊢
    rw [coefficient_append, scaled_coefficient, ih]
    simp [combinationCoeffs]

private def mergeLeading {n : ℕ} (t : Fin n × ℤ) : List (Fin n × ℤ) → List (Fin n × ℤ)
  | [] => [t]
  | s :: rest =>
    if t.1 = s.1 then (s.1, t.2 + s.2) :: rest else t :: s :: rest

private theorem coefficient_mergeLeading {n : ℕ} (t : Fin n × ℤ)
    (rest : List (Fin n × ℤ)) (i : Fin n) :
    coefficient (mergeLeading t rest) i = coefficient (t :: rest) i := by
  cases rest with
  | nil => rfl
  | cons s rest =>
    by_cases h : t.1 = s.1
    · by_cases hi : s.1 = i <;> simp [mergeLeading, coefficient, h, hi, Int.add_assoc]
    · simp [mergeLeading, h]

private theorem coefficient_fold_mergeLeading {n : ℕ} (terms : List (Fin n × ℤ))
    (i : Fin n) :
    coefficient (terms.foldr mergeLeading []) i = coefficient terms i := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldr_cons, coefficient_mergeLeading]
    simpa [coefficient] using congrArg (fun z => (if t.1 = i then t.2 else 0) + z) ih

private theorem coefficient_zero_of_all {n : ℕ} (terms : List (Fin n × ℤ))
    (h : terms.all (fun t => decide (t.2 = 0)) = true) (i : Fin n) :
    coefficient terms i = 0 := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨ht, hr⟩ := Bool.and_eq_true_iff.mp h
    have ht' : t.2 = 0 := of_decide_eq_true ht
    have hz := ih hr
    change (if t.1 = i then t.2 else 0) + coefficient rest i = 0
    simp [ht', hz]

private def bitSort {n : ℕ} : ℕ → List (Fin n × ℤ) → List (Fin n × ℤ)
  | 0, terms => terms
  | k + 1, terms =>
    let bit (t : Fin n × ℤ) := t.1.val.testBit k
    bitSort k (terms.filter bit) ++ bitSort k (terms.filter (fun t => !(bit t)))

private theorem bitSort_perm {n : ℕ} (k : ℕ) (terms : List (Fin n × ℤ)) :
    (bitSort k terms).Perm terms := by
  induction k generalizing terms with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    let bit (t : Fin n × ℤ) := t.1.val.testBit k
    change (bitSort k (terms.filter bit) ++ bitSort k (terms.filter (fun t => !(bit t)))).Perm terms
    exact ((ih _).append (ih _)).trans (List.filter_append_perm bit terms)

private def sortedTerms {n : ℕ} (terms : List (Fin n × ℤ)) : List (Fin n × ℤ) :=
  bitSort (n.log2 + 1) terms

private def columnsZero {n : ℕ} (terms : List (Fin n × ℤ)) : Bool :=
  ((sortedTerms terms).foldr mergeLeading []).all (fun t => decide (t.2 = 0))

private theorem columnsZero_sound {n : ℕ} (terms : List (Fin n × ℤ))
    (h : columnsZero terms = true) (i : Fin n) : coefficient terms i = 0 := by
  have hmerge := coefficient_zero_of_all _ h i
  rw [coefficient_fold_mergeLeading] at hmerge
  have hperm : (sortedTerms terms).Perm terms := bitSort_perm _ _
  have heq : coefficient (sortedTerms terms) i = coefficient terms i := by
    unfold coefficient
    exact (hperm.map (fun t : Fin n × ℤ => if t.1 = i then t.2 else 0)).sum_eq
  rwa [heq] at hmerge

inductive Refutation (n : ℕ) where
  | combination : List (Nat × Nat) → Refutation n
  | split : Fin n → ℤ → Refutation n → Refutation n → Refutation n

private def zeroRow {n : ℕ} : Row n := ⟨[], 0⟩

private def upperRow {n : ℕ} (i : Fin n) (k : ℤ) : Row n := ⟨[(i, 1)], k⟩
private def lowerRow {n : ℕ} (i : Fin n) (k : ℤ) : Row n := ⟨[(i, -1)], -k⟩

-- Certificate indices normally increase, so retain the suffix after each lookup.
private def weightedFrom {n : ℕ} (rows : List (Row n)) (offset : ℕ)
    (suffix : List (Row n)) : List (ℕ × ℕ) → WeightedRows n
  | [] => []
  | (index, weight) :: rest =>
    let next := if offset ≤ index then suffix.drop (index - offset) else rows.drop index
    (weight, next.head?.getD zeroRow) :: weightedFrom rows index next rest

private theorem weightedFrom_eq {n : ℕ} (rows : List (Row n))
    (offset : ℕ) (payload : List (ℕ × ℕ)) :
    weightedFrom rows offset (rows.drop offset) payload =
      payload.map (fun entry => (entry.2, (rows[entry.1]?).getD zeroRow)) := by
  induction payload generalizing offset with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨index, weight⟩ := entry
    have hnext : (if offset ≤ index then (rows.drop offset).drop (index - offset)
        else rows.drop index) = rows.drop index := by
      split
      · rw [List.drop_drop, Nat.add_sub_of_le (by assumption)]
      · rfl
    simp only [weightedFrom, hnext, ih, List.head?_drop, List.map_cons]

private def weighted {n : ℕ} (rows : List (Row n)) (payload : List (Nat × Nat)) :
    WeightedRows n := weightedFrom rows 0 rows payload

private theorem weighted_eq {n : ℕ} (rows : List (Row n)) (payload : List (Nat × Nat)) :
    weighted rows payload =
      payload.map (fun entry => (entry.2, (rows[entry.1]?).getD zeroRow)) := by
  simpa only [weighted, List.drop_zero] using weightedFrom_eq rows 0 payload

def check {n : ℕ} (rows : List (Row n)) : Refutation n → Bool
  | .combination payload =>
    let selected := weighted rows payload
    decide (combinationRhs selected < 0) &&
      columnsZero (weightedTerms selected)
  | .split i k left right =>
    check (upperRow i k :: rows) left && check (lowerRow i (k+1) :: rows) right

/-- A verified refutation excludes every integer assignment to the profile.
The two children cover the disjoint integer intervals below and above the cut. -/
theorem false_of_checked {n : ℕ} (x : Fin n → ℤ) (rows : List (Row n))
    (proof : Refutation n) (hcheck : check rows proof = true)
    (hrows : ∀ row ∈ rows, lhs x row ≤ row.rhs) : False := by
  induction proof generalizing rows with
  | combination payload =>
    change (decide (combinationRhs (weighted rows payload) < 0) &&
      columnsZero (weightedTerms (weighted rows payload))) = true at hcheck
    obtain ⟨hrhs, hcoeff⟩ := Bool.and_eq_true_iff.mp hcheck
    have hvalid (row : ℕ × Row n) (hrow : row ∈ weighted rows payload) :
        lhs x row.2 ≤ row.2.rhs := by
      rw [weighted_eq] at hrow
      obtain ⟨index, _, rfl⟩ := List.mem_map.mp hrow
      cases he : rows[index.1]? with
      | none => simp [lhs, zeroRow]
      | some r =>
        simpa only [he, Option.getD_some] using hrows r (List.mem_of_getElem? he)
    have h := combine_le x (weighted rows payload) hvalid
    have hzero (i : Fin n) : combinationCoeffs (weighted rows payload) i = 0 :=
      (flat_coefficient (weighted rows payload) i).symm.trans
        (columnsZero_sound _ hcoeff i)
    simp only [hzero, zero_mul, sum_const_zero] at h
    exact (not_lt_of_ge h) (of_decide_eq_true hrhs)
  | split i k left right ihLeft ihRight =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases hx : x i ≤ k
    · apply ihLeft _ hl
      intro row h
      rcases List.mem_cons.mp h with rfl | h
      · simpa [lhs, upperRow] using hx
      · exact hrows row h
    · apply ihRight _ hr
      intro row h
      rcases List.mem_cons.mp h with rfl | h
      · have h : k + 1 ≤ x i := by omega
        simpa [lhs, lowerRow] using (neg_le_neg h)
      · exact hrows row h

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9IntegerProfileReplay
