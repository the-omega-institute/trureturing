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

/-- The prefix sum of `F k j - F k 0` gives an alternating edge primitive.
Its value on a forward edge is `F i 0`, which restores the base-column
term when taking the coboundary. -/
theorem exists_alternating_column_primitive (F : Fin n → Fin n → A)
    (hzero : ∀ i, F i i = 0 ∧ F i (next i) = 0)
    (hskew : ∀ i j, (F i (next j) - F i j) + (F j (next i) - F j i) = 0) :
    ∃ B : Fin n → Fin n → A,
      (∀ i, B i i = 0) ∧ (∀ i j, B i j = -B j i) ∧
      (∀ i j, B (next i) j - B i j + B i (next i) = F i j) := by
  let Δ (i j : Fin n) := F i (next j) - F i j
  let K (k l : ℕ) := Δ (Fin.ofNat n k) (Fin.ofNat n l)
  let B (i j : Fin n) := ∑ k ∈ Finset.range i.val, (F (Fin.ofNat n k) j - F (Fin.ofNat n k) 0)
  have hneg (i j : Fin n) : Δ i j = -Δ j i := (eq_neg_iff_add_eq_zero).mpr (hskew i j)
  have hprefix (i j : Fin n) :
      ∑ l ∈ Finset.range j.val, Δ i (Fin.ofNat n l) = F i j - F i 0 :=
    sum_prefix_difference (F i) j
  have hdouble (i j : Fin n) :
      B i j = ∑ k ∈ Finset.range i.val, ∑ l ∈ Finset.range j.val, K k l :=
    Finset.sum_congr rfl fun k _ => (hprefix (Fin.ofNat n k) j).symm
  have hdiag (i : Fin n) : B i i = 0 := by
    rw [hdouble, ← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ (fun p _ => Prod.swap_swap p)
    · exact fun p _ => hskew (Fin.ofNat n p.1) (Fin.ofNat n p.2)
    · rintro ⟨k, l⟩ _ hne heq
      have hkl : l = k := congrArg Prod.fst heq
      subst l
      exact hne (by simp [K, Δ, (hzero _).1, (hzero _).2])
    · rintro ⟨k, l⟩ hp
      rw [Finset.mem_product] at hp ⊢
      exact hp.symm
  have hanti (i j : Fin n) : B i j = -B j i := by
    rw [hdouble, hdouble, Finset.sum_comm (s := Finset.range j.val), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => hneg (Fin.ofNat n k) (Fin.ofNat n l)
  have htotal (j : Fin n) : ∑ i, (F i j - F i 0) = 0 := by
    simp_rw [← hprefix _ j]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    simp_rw [hneg _ (Fin.ofNat n l), Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr (sum_cyclic_difference (F (Fin.ofNat n l)))
  have hstep (i j : Fin n) : B (next i) j - B i j = F i j - F i 0 :=
    prefix_next_sub (fun k => F k j - F k 0) (htotal j) i
  have hedge (i : Fin n) : B i (next i) = F i 0 := by
    have h := hstep i i
    rw [hdiag i, sub_zero, (hzero i).1, zero_sub, hanti (next i) i] at h
    exact neg_injective h
  refine ⟨B, hdiag, hanti, fun i j => ?_⟩
  rw [hstep, hedge, sub_add_cancel]

end BipartiteLadder
