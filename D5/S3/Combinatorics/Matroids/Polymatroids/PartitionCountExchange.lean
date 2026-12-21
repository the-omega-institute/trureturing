/- GID: D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral polymatroid bases admit simultaneous reciprocal unit exchanges. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Symmetric exchange of integral partition counts -/

@[expose] public section

namespace D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange

open Finset

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A normalized monotone submodular integer rank on subsets of the label set. -/
structure IsRank (r : Finset L → ℤ) : Prop where
  empty : r ∅ = 0
  mono : ∀ ⦃S T⦄, S ⊆ T → r S ≤ r T
  submod : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T

/-- A nonnegative integral vector satisfying all rank inequalities and total rank equality. -/
def IsIntegralBase (r : Finset L → ℤ) (x : L → ℤ) : Prop :=
  (∀ k, 0 ≤ x k) ∧ (∀ S : Finset L, ∑ k ∈ S, x k ≤ r S) ∧
    ∑ k, x k = r univ

/-- Transfer one unit from label `i` to label `j`. -/
def transfer (x : L → ℤ) (i j : L) : L → ℤ :=
  fun k => x k - (if k = i then 1 else 0) + (if k = j then 1 else 0)

private theorem tight_union_inter {r : Finset L → ℤ} (hr : IsRank r)
    {x : L → ℤ} (hx : IsIntegralBase r x) {S T : Finset L}
    (hS : ∑ k ∈ S, x k = r S) (hT : ∑ k ∈ T, x k = r T) :
    (∑ k ∈ S ∪ T, x k = r (S ∪ T)) ∧
      (∑ k ∈ S ∩ T, x k = r (S ∩ T)) := by
  have hm := Finset.sum_union_inter (f := x) (s₁ := S) (s₂ := T)
  have hu := hx.2.1 (S ∪ T)
  have hi := hx.2.1 (S ∩ T)
  have hs := hr.submod S T
  omega

omit [Fintype L] in
private theorem sum_transfer (x : L → ℤ) (i j : L) (S : Finset L) :
    ∑ k ∈ S, transfer x i j k =
      (∑ k ∈ S, x k) - (if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0) := by
  simp [transfer, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']

private theorem transfer_base {r : Finset L → ℤ} {x : L → ℤ}
    (hx : IsIntegralBase r x) {i j : L} (hpos : 0 < x i)
    (htight : ∀ S : Finset L, (∑ k ∈ S, x k = r S) → j ∈ S → i ∈ S) :
    IsIntegralBase r (transfer x i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hk := hx.1 k
    have hsub : 0 ≤ x k - (if k = i then 1 else 0) := by
      split_ifs with hki
      · subst k
        omega
      · omega
    have hadd : 0 ≤ (if k = j then (1 : ℤ) else 0) := by
      split_ifs <;> omega
    exact add_nonneg hsub hadd
  · intro S
    rw [sum_transfer]
    have h := hx.2.1 S
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    · omega
    · omega
    · have hne : (∑ k ∈ S, x k) ≠ r S := fun he => hi (htight S he hj)
      omega
    · omega
  · rw [sum_transfer]
    simp [hx.2.2]

/-- Two integral bases admit a reciprocal exchange at any prescribed surplus label. -/
theorem symmetric_exchange {r : Finset L → ℤ} (hr : IsRank r)
    {x y : L → ℤ} (hx : IsIntegralBase r x) (hy : IsIntegralBase r y)
    {i : L} (hi : y i < x i) :
    ∃ j, x j < y j ∧ IsIntegralBase r (transfer x i j) ∧
      IsIntegralBase r (transfer y j i) := by
  classical
  -- A contains every x-tight set avoiding i.
  let FA := (univ : Finset L).powerset.filter
    (fun S => i ∉ S ∧ ∑ k ∈ S, x k = r S)
  have hFA : FA.Nonempty := ⟨∅, by simp [FA, hr.empty]⟩
  obtain ⟨A, hA, hmax⟩ := FA.exists_max_image card hFA
  have hAt : i ∉ A ∧ ∑ k ∈ A, x k = r A := (mem_filter.mp hA).2
  have hAall : ∀ S : Finset L, i ∉ S → (∑ k ∈ S, x k = r S) → S ⊆ A := by
    intro S hSi hSt
    have hu := (tight_union_inter hr hx hAt.2 hSt).1
    have hm : A ∪ S ∈ FA := by simp [FA, hAt.1, hSi, hu]
    have heq : A = A ∪ S := eq_of_subset_of_card_le subset_union_left (hmax _ hm)
    exact heq ▸ subset_union_right
  -- B is contained in every y-tight set containing i.
  let FB := (univ : Finset L).powerset.filter
    (fun S => i ∈ S ∧ ∑ k ∈ S, y k = r S)
  have hFB : FB.Nonempty := ⟨univ, by simp [FB, hy.2.2]⟩
  obtain ⟨B, hB, hmin⟩ := FB.exists_min_image card hFB
  have hBt : i ∈ B ∧ ∑ k ∈ B, y k = r B := (mem_filter.mp hB).2
  have hBall : ∀ S : Finset L, i ∈ S → (∑ k ∈ S, y k = r S) → B ⊆ S := by
    intro S hSi hSt
    have hu := (tight_union_inter hr hy hBt.2 hSt).2
    have hm : B ∩ S ∈ FB := by simp [FB, hBt.1, hSi, hu]
    have heq : B ∩ S = B := eq_of_subset_of_card_le inter_subset_left (hmin _ hm)
    exact heq ▸ inter_subset_right
  -- Submodularity compares the two sums on B \ A.
  have hxd := Finset.sum_sdiff (f := x) (show A ⊆ A ∪ B from subset_union_left)
  have hyd := Finset.sum_sdiff (f := y) (show A ∩ B ⊆ B from inter_subset_right)
  have hsetx : (A ∪ B) \ A = B \ A := by ext k; simp; tauto
  have hsety : B \ (A ∩ B) = B \ A := by ext k; simp
  rw [hsetx] at hxd
  rw [hsety] at hyd
  have hxu := hx.2.1 (A ∪ B)
  have hyi := hy.2.1 (A ∩ B)
  have hs := hr.submod A B
  have hsum : (∑ k ∈ B \ A, x k) ≤ ∑ k ∈ B \ A, y k := by omega
  have him : i ∈ B \ A := mem_sdiff.mpr ⟨hBt.1, hAt.1⟩
  have hex : ∃ j ∈ B \ A, x j < y j := by
    by_contra! h
    have hlt : (∑ k ∈ B \ A, y k) < ∑ k ∈ B \ A, x k :=
      sum_lt_sum h ⟨i, him, hi⟩
    omega
  obtain ⟨j, hj, hjlt⟩ := hex
  have hjm := mem_sdiff.mp hj
  refine ⟨j, hjlt, transfer_base hx (lt_of_le_of_lt (hy.1 i) hi) ?_,
    transfer_base hy (lt_of_le_of_lt (hx.1 j) hjlt) ?_⟩
  · intro S ht hjS
    by_contra hn
    exact hjm.2 (hAall S hn ht hjS)
  · intro S ht hiS
    exact hBall S hiS ht hjm.1

end D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange
