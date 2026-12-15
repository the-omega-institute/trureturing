/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Disjointness matches two ten-block pencils with nine covered points per block. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Unique disjoint partners from the traces of two pencils. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I J : Type*} [DecidableEq V]

private theorem single_partner (A : Finset V) (C : Finset J) (W : J → Finset V)
    (n : C.card = 10) (count : (A ∩ C.biUnion W).card = 9)
    (cap : ∀ j ∈ C, (A ∩ W j).card ≤ 1)
    (sep : ∀ ⦃j k⦄, j ∈ C → k ∈ C → j ≠ k → Disjoint (A ∩ W j) (A ∩ W k)) :
    ∃! j, j ∈ C ∧ Disjoint A (W j) := by
  classical
  let H := C.filter fun j => ¬ Disjoint A (W j)
  have eq : A ∩ C.biUnion W = H.biUnion (fun j => A ∩ W j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨xa, xw⟩ := Finset.mem_inter.mp hx
      obtain ⟨j, jc, xj⟩ := Finset.mem_biUnion.mp xw
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
        ⟨jc, fun d => Finset.disjoint_left.mp d xa xj⟩, Finset.mem_inter.mpr ⟨xa, xj⟩⟩
    intro hx
    obtain ⟨j, jh, xj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨xa, xw⟩ := Finset.mem_inter.mp xj
    exact Finset.mem_inter.mpr ⟨xa, Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp jh).1, xw⟩⟩
  have nh : H.card = 9 := by
    rw [eq, Finset.card_biUnion] at count
    · have one (j : J) (jh : j ∈ H) : (A ∩ W j).card = 1 := by
        obtain ⟨jc, nd⟩ := Finset.mem_filter.mp jh
        have pos : 0 < (A ∩ W j).card := Finset.card_pos.mpr (by
          by_contra h
          exact nd (Finset.disjoint_left.mpr fun x xa xj =>
            h ⟨x, Finset.mem_inter.mpr ⟨xa, xj⟩⟩))
        exact le_antisymm (cap j jc) pos
      rw [Finset.sum_congr rfl one] at count
      simpa using count
    exact fun _ hj _ hk ne => sep (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 ne
  have parts := Finset.card_filter_add_card_filter_not (s := C) (fun j => Disjoint A (W j))
  unfold H at nh
  have only : (C.filter fun j => Disjoint A (W j)).card = 1 := by omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp only
  have self : j ∈ C.filter (fun i => Disjoint A (W i)) := by rw [hj]; simp
  refine ⟨j, Finset.mem_filter.mp self, ?_⟩
  intro k hk
  have mem : k ∈ C.filter (fun i => Disjoint A (W i)) := Finset.mem_filter.mpr hk
  rw [hj] at mem
  exact Finset.mem_singleton.mp mem

theorem pencil_matching (R : Finset I) (C : Finset J) (r : I → Finset V) (c : J → Finset V)
    (nr : R.card = 10) (nc : C.card = 10)
    (row : ∀ i ∈ R, (r i ∩ C.biUnion c).card = 9)
    (col : ∀ j ∈ C, (c j ∩ R.biUnion r).card = 9)
    (cross : ∀ i ∈ R, ∀ j ∈ C, (r i ∩ c j).card ≤ 1)
    (sr : ∀ i ∈ R, ∀ ⦃j k⦄, j ∈ C → k ∈ C → j ≠ k →
      Disjoint (r i ∩ c j) (r i ∩ c k))
    (sc : ∀ j ∈ C, ∀ ⦃i k⦄, i ∈ R → k ∈ R → i ≠ k →
      Disjoint (c j ∩ r i) (c j ∩ r k)) :
    (∀ i ∈ R, ∃! j, j ∈ C ∧ Disjoint (r i) (c j)) ∧
    (∀ j ∈ C, ∃! i, i ∈ R ∧ Disjoint (c j) (r i)) := by
  refine ⟨fun i hi => single_partner _ C c nc (row i hi) (cross i hi) (sr i hi), ?_⟩
  intro j hj
  apply single_partner _ R r nr (col j hj) _ (sc j hj)
  intro i hi
  rw [Finset.inter_comm]
  exact cross i hi j hj

end CPECCBridge
