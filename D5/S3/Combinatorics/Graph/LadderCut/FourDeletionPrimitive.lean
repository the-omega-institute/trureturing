/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionPrimitive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionPrimitive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An alternating column edge primitive for skew cyclic differences. -/

import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadder

/-!
# The column edge primitive

The column step of the four-deletion calculation (trureturing #43629) works
over any additive commutative group. Integrating the skew difference table
over two initial segments constructs the alternating edge cochain.
-/

set_option autoImplicit false

open scoped BigOperators

namespace BipartiteLadder

variable {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]

private theorem sum_cyclic_difference (f : Fin n → A) :
    ∑ i, (f (next i) - f i) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f

private theorem sum_prefix_difference (f : Fin n → A) (i : Fin n) :
    ∑ k ∈ Finset.range i.val, (f (next (Fin.ofNat n k)) - f (Fin.ofNat n k)) =
      f i - f 0 := by
  let g (k : ℕ) := f (Fin.ofNat n k)
  have hnext (k : Fin n) : next k = Fin.ofNat n (k.val + 1) := by
    change k + Fin.ofNat n 1 = _
    exact Fin.add_ofNat k 1
  calc
    _ = ∑ k ∈ Finset.range i.val, (g (k + 1) - g k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := (Finset.mem_range.mp hk).trans i.isLt
      simp [g, hnext, Nat.mod_eq_of_lt hkn]
    _ = f i - f 0 := by rw [Finset.sum_range_sub]; simp [g]

private theorem prefix_next_sub (f : Fin n → A) (htotal : ∑ k, f k = 0) (i : Fin n) :
    (∑ k ∈ Finset.range (next i).val, f (Fin.ofNat n k)) -
      (∑ k ∈ Finset.range i.val, f (Fin.ofNat n k)) = f i := by
  let g (k : ℕ) := f (Fin.ofNat n k)
  change (∑ k ∈ Finset.range (next i).val, g k) - (∑ k ∈ Finset.range i.val, g k) = f i
  rcases next_index i with hi | ⟨hzero, hlast⟩
  · rw [hi, Finset.sum_range_succ, add_comm, add_sub_cancel_right]
    simp [g]
  · have hfull : ∑ k ∈ Finset.range n, g k = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [g] using htotal
    rw [← hlast, Finset.sum_range_succ] at hfull
    rw [hzero, Finset.sum_range_zero, zero_sub, neg_eq_iff_add_eq_zero]
    simpa [g] using hfull

end BipartiteLadder
