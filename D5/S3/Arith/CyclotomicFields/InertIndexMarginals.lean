/- GID: D5/S3/Arith/CyclotomicFields/InertIndexMarginals
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/InertIndexMarginals
   mirror-E: none(waiver:conditional-inert-residue-index-solver)
   anchors: []
   utility: none
   digest: Sorted prefixCost marginals certify exact finite collision cost minima and force geometric look-back in fixed residue subtrees. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.InertIndexMarginals

open scoped BigOperators

def prefixCost (m : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, m j

private theorem prefix_step (m : ℕ → ℤ) (n : ℕ) :
    prefixCost m (n+1)=prefixCost m n+m n := by
  exact Finset.sum_range_succ m n

/-- A cutoff supports the full integer prefixCost cost, including competitors
on either side of the selected prefixCost. -/
theorem prefix_support (m : ℕ → ℤ) (k n : ℕ) (τ : ℤ)
    (lo : ∀ j, j<k → m j≤τ) (hi : ∀ j, k≤j → j<n → τ≤m j) :
    prefixCost m k+τ*(↑n-↑k) ≤ prefixCost m n := by
  have small : ∀ t : ℕ, t≤k →
      prefixCost m k ≤ prefixCost m t+τ*(↑k-↑t) := by
    clear hi
    intro t ht
    induction k with
    | zero =>
        have e : t=0 := by omega
        subst t
        simp
    | succ k ih =>
        by_cases e : t=k+1
        · subst t
          simp
        · have ht' : t≤k := by omega
          have h := ih (fun j hj => lo j (by omega)) ht'
          have h' := lo k (by omega)
          rw [prefix_step,Nat.cast_succ]
          linarith
  have big (d : ℕ) (hd : k+d≤n) :
      prefixCost m k+τ*(d:ℤ) ≤ prefixCost m (k+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
        change prefixCost m k+τ*((d+1:ℕ):ℤ) ≤ prefixCost m (k+(d+1))
        rw [show k+(d+1)=k+d+1 by omega,prefix_step,Nat.cast_succ]
        have hh := hi (k+d) (by omega) (by omega)
        have h := ih (by omega)
        linarith
  by_cases ht : n≤k
  · linarith only [small n ht]
  · have h := big (n-k) (by omega)
    rw [Nat.add_sub_of_le (by omega),Nat.cast_sub (by omega)] at h
    exact h

/-- A single common cutoff certifies the exact min-convolution optimum.
The statement also covers finite capacities: no out-of-range index is used
if the competing prefixes are restricted to their finite lengths. -/
theorem merged_prefix_minimum {I : Type*} (s : Finset I) (m : I → ℕ → ℤ)
    (x y : I → ℕ) (τ : ℤ)
    (lo : ∀ i ∈ s, ∀ j, j<x i → m i j≤τ)
    (hi : ∀ i ∈ s, ∀ j, x i≤j → j<y i → τ≤m i j)
    (total : ∑ i ∈ s, x i = ∑ i ∈ s, y i) :
    (∑ i ∈ s, prefixCost (m i) (x i)) ≤ ∑ i ∈ s, prefixCost (m i) (y i) := by
  have h := Finset.sum_le_sum (fun i hi' => prefix_support (m i) (x i) (y i) τ (lo i hi') (hi i hi'))
  have hcast : (∑ i ∈ s, (x i:ℤ)) = ∑ i ∈ s, (y i:ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, total]
  rw [Finset.sum_add_distrib] at h
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,hcast,sub_self,add_zero] at h
  exact h

end D5.S3.Arith.CyclotomicFields.InertIndexMarginals
