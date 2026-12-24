/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ArrayDefect
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ArrayDefect
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Missing grid positions and unused points have a fixed total. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Counting the union of row and column traces after removing both centers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I J : Type*} [DecidableEq V]

theorem array_defect (U A : Finset V) (nu : U.card = 101) (na : A.card = 9)
    (R : Finset I) (C : Finset J) (r : I → Finset V) (c : J → Finset V)
    (n : R.card + C.card = 14)
    (nr : ∀ i ∈ R, (r i).card = 10) (nc : ∀ j ∈ C, (c j).card = 10)
    (dr : ∀ ⦃i k⦄, i ∈ R → k ∈ R → i ≠ k → Disjoint (r i) (r k))
    (dc : ∀ ⦃j l⦄, j ∈ C → l ∈ C → j ≠ l → Disjoint (c j) (c l))
    (cross : ∀ i ∈ R, ∀ j ∈ C, (r i ∩ c j).card ≤ 1)
    (da : Disjoint A (R.biUnion r ∪ C.biUnion c))
    (sub : A ∪ (R.biUnion r ∪ C.biUnion c) ⊆ U) :
    ((R ×ˢ C).filter fun p => Disjoint (r p.1) (c p.2)).card +
      (U \ (A ∪ (R.biUnion r ∪ C.biUnion c))).card + 48 = R.card * C.card := by
  classical
  let P := R ×ˢ C
  let f (p : I × J) := r p.1 ∩ c p.2
  let H := P.filter fun p => ¬ Disjoint (r p.1) (c p.2)
  have union : H.biUnion f = R.biUnion r ∩ C.biUnion c := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, xp⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨ir, jc⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨xi, xj⟩ := Finset.mem_inter.mp xp
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, ir, xi⟩,
        Finset.mem_biUnion.mpr ⟨_, jc, xj⟩⟩
    intro hx
    obtain ⟨xr, xc⟩ := Finset.mem_inter.mp hx
    obtain ⟨i, ir, xi⟩ := Finset.mem_biUnion.mp xr
    obtain ⟨j, jc, xj⟩ := Finset.mem_biUnion.mp xc
    exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ir, jc⟩, fun d => Finset.disjoint_left.mp d xi xj⟩,
      Finset.mem_inter.mpr ⟨xi, xj⟩⟩
  have hits : (R.biUnion r ∩ C.biUnion c).card = H.card := by
    rw [← union, Finset.card_biUnion]
    · calc
        _ = ∑ _p ∈ H, 1 := by
          apply Finset.sum_congr rfl
          intro p hp
          obtain ⟨pp, nd⟩ := Finset.mem_filter.mp hp
          obtain ⟨ir, jc⟩ := Finset.mem_product.mp pp
          have pos : 0 < (f p).card := Finset.card_pos.mpr (by
            by_contra h
            exact nd (Finset.disjoint_left.mpr fun x xi xj =>
              h ⟨x, Finset.mem_inter.mpr ⟨xi, xj⟩⟩))
          exact le_antisymm (cross _ ir _ jc) pos
        _ = _ := by simp
    intro p hp q hq ne
    obtain ⟨ir, jc⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨kr, lc⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    apply Finset.disjoint_left.mpr
    intro x xp xq
    obtain ⟨xi, xj⟩ := Finset.mem_inter.mp xp
    obtain ⟨xk, xl⟩ := Finset.mem_inter.mp xq
    exact ne (Prod.ext (Classical.byContradiction fun h => Finset.disjoint_left.mp (dr ir kr h) xi xk)
      (Classical.byContradiction fun h => Finset.disjoint_left.mp (dc jc lc h) xj xl))
  have rows : (R.biUnion r).card = R.card * 10 := by
    rw [Finset.card_biUnion (by exact fun _ hi _ hk ne => dr hi hk ne)]
    exact (Finset.sum_congr rfl nr).trans (by simp)
  have cols : (C.biUnion c).card = C.card * 10 := by
    rw [Finset.card_biUnion (by exact fun _ hj _ hl ne => dc hj hl ne)]
    exact (Finset.sum_congr rfl nc).trans (by simp)
  have parts := Finset.card_filter_add_card_filter_not
    (s := R ×ˢ C) (fun p => Disjoint (r p.1) (c p.2))
  rw [Finset.card_product] at parts
  have count := Finset.card_union_add_card_inter (R.biUnion r) (C.biUnion c)
  have limit := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint da] at limit
  rw [Finset.card_sdiff_of_subset sub, Finset.card_union_of_disjoint da]
  unfold H P at hits
  omega

end CPECCBridge
