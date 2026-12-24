/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilExtension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilExtension
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A saturated pencil extends by two disjoint eleven-sets. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.PencilSaturation

/-! A two-block extension for the involution obstruction in Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V]

theorem pencil_extension (hv : Fintype.card V = 112)
    (C : Finset I) (W : I → Finset V) (hk : ∀ i ∈ C, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1)
    (many : 104 ≤ C.card) (partner : ∀ i ∈ C, ∃ j ∈ C, Disjoint (W i) (W j))
    (T : Finset V) (ht : T.card = 10) (z q : V) (hz : z ∉ T) (hq : q ∉ T) (ne : z ≠ q)
    (miss : ∀ x ∈ T, ¬ (packedGraph C W).Adj x z)
    (cover : ∀ x : V, x ≠ z → x ≠ q → x ∉ T → (packedGraph C W).Adj x z)
    (deg : (C.filter fun i => z ∈ W i).card = 10)
    (dq : (C.filter fun i => q ∈ W i).card = 10)
    (mate : ∀ i ∈ C, q ∈ W i → ∃ j ∈ C, z ∈ W j ∧ Disjoint (W i) (W j))
    (a : V → ℕ) (rep : ∀ x ∈ T, (C.filter fun i => x ∈ W i).card + a x = 10)
    (f : V → V) (inv : Function.Involutive f) (swap : f z = q)
    (act : ∀ i ∈ C, ∃ j ∈ C, (W i).image f = W j) :
    ∃ B : Finset V, B.card = 11 ∧ (B.image f).card = 11 ∧ Disjoint B (B.image f) ∧
      ∀ i ∈ C, (W i ∩ B).card ≤ 1 ∧ (W i ∩ B.image f).card ≤ 1 := by
  classical
  have zero := pencil_saturation hv C W hk hl many partner T ht z q hz hq ne
    miss cover deg dq mate a rep
  have thin (i : I) (hi : i ∈ C) : (W i ∩ T).card ≤ 1 := by
    have le := single_le_sum (f := fun j => (W j ∩ T).card - 1)
      (fun _ _ => Nat.zero_le _) hi
    omega
  let P := C.filter fun i => z ∈ W i
  let Q := C.filter fun i => q ∈ W i
  have hit (i : I) (hi : i ∈ Q) : (W i ∩ T).Nonempty := by
    obtain ⟨ic, qi⟩ := mem_filter.mp hi
    obtain ⟨j, jc, zj, dis⟩ := mate i ic qi
    have jp : j ∈ P := mem_filter.mpr ⟨jc, zj⟩
    have zi : z ∉ W i := fun h => disjoint_left.mp dis h zj
    by_contra empty
    have sub : (W i).erase q ⊆ (P.erase j).biUnion (fun k => W i ∩ W k) := by
      intro x hx
      obtain ⟨xq, xi⟩ := mem_erase.mp hx
      have edge := cover x (fun e => zi (e ▸ xi)) xq
        (fun xt => empty ⟨x, mem_inter.mpr ⟨xi, xt⟩⟩)
      obtain ⟨k, kc, xk, zk⟩ := (packedGraph_adj_iff C W x z).mp edge
      have kj : k ≠ j := fun e => disjoint_left.mp dis xi (e ▸ xk)
      exact mem_biUnion.mpr ⟨k, mem_erase.mpr ⟨kj, mem_filter.mpr
        ⟨kc, mem_of_mem_erase zk⟩⟩, mem_inter.mpr ⟨xi, xk⟩⟩
    have bd : ((W i).erase q).card ≤ (P.erase j).card := by
      calc
        _ ≤ _ := card_le_card sub
        _ ≤ ∑ k ∈ P.erase j, (W i ∩ W k).card := card_biUnion_le
        _ ≤ ∑ _k ∈ P.erase j, 1 := by
          apply sum_le_sum
          intro k h
          obtain ⟨kc, zk⟩ := mem_filter.mp (mem_of_mem_erase h)
          exact hl ic kc (fun e => zi (e.symm ▸ zk))
        _ = _ := by simp
    rw [card_erase_of_mem qi, hk i ic, card_erase_of_mem jp, show P.card = 10 from deg] at bd
    omega
  let U := Q.biUnion (fun i => W i ∩ T)
  have eq : U = T := by
    have dis : Set.PairwiseDisjoint (↑Q : Set I) (fun i => W i ∩ T) := by
      intro i hi j hj ij
      obtain ⟨ic, qi⟩ := mem_filter.mp hi
      obtain ⟨jc, qj⟩ := mem_filter.mp hj
      apply disjoint_left.mpr
      intro x xi xj
      have e := card_le_one.mp (hl ic jc ij) x
        (mem_inter.mpr ⟨(mem_inter.mp xi).1, (mem_inter.mp xj).1⟩) q (mem_inter.mpr ⟨qi, qj⟩)
      exact hq (e ▸ (mem_inter.mp xi).2)
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hi).2
    · unfold U
      rw [card_biUnion dis, ht]
      calc
        10 = ∑ _i ∈ Q, 1 := by simp [Q, dq]
        _ ≤ _ := sum_le_sum fun i hi => card_pos.mpr (hit i hi)
  let B := insert z T
  have lim (i : I) (hi : i ∈ C) : (W i ∩ B).card ≤ 1 := by
    by_cases zi : z ∈ W i
    · have sub : W i ∩ B ⊆ {z} := by
        intro x hx
        obtain ⟨xi, xb⟩ := mem_inter.mp hx
        by_contra h
        have xz := mt mem_singleton.mpr h
        exact miss x ((mem_insert.mp xb).resolve_left xz) ((packedGraph_adj_iff C W x z).mpr
          ⟨i, hi, xi, mem_erase.mpr ⟨Ne.symm xz, zi⟩⟩)
      exact (card_le_card sub).trans (by simp)
    · apply le_trans _ (thin i hi)
      apply card_le_card
      intro x hx
      obtain ⟨xi, xb⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨xi, (mem_insert.mp xb).resolve_left (fun e => zi (e ▸ xi))⟩
  have nb : B.card = 11 := by unfold B; rw [card_insert_of_notMem hz, ht]
  have lim' (i : I) (hi : i ∈ C) : (W i ∩ B.image f).card ≤ 1 := by
    obtain ⟨j, hj, e⟩ := act i hi
    have sub : (W i ∩ B.image f).image f ⊆ W j ∩ B := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨yi, yb⟩ := mem_inter.mp hy
      obtain ⟨u, ub, rfl⟩ := mem_image.mp yb
      exact mem_inter.mpr ⟨e ▸ mem_image_of_mem f yi, by rw [inv]; exact ub⟩
    exact (card_image_of_injective _ inv.injective).symm.le.trans
      ((card_le_card sub).trans (lim j hj))
  refine ⟨B, nb, (card_image_of_injective _ inv.injective).trans nb, ?_,
    fun i hi => ⟨lim i hi, lim' i hi⟩⟩
  have qb : q ∈ B.image f := mem_image.mpr ⟨z, mem_insert_self _ _, swap⟩
  apply disjoint_left.mpr
  intro x xb xf
  rcases mem_insert.mp xb with xz | xt
  · obtain ⟨y, yb, e⟩ := mem_image.mp xf
    have ey : y = q := by rw [← swap, ← xz, ← e, inv]
    exact (show q ∉ B by simp [B, ne.symm, hq]) (ey ▸ yb)
  · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp (show x ∈ U from eq.symm ▸ xt)
    obtain ⟨ic, qi⟩ := mem_filter.mp hi
    have xq := card_le_one.mp (lim' i ic) x (mem_inter.mpr ⟨(mem_inter.mp hx).1, xf⟩)
      q (mem_inter.mpr ⟨qi, qb⟩)
    exact hq (xq ▸ xt)

end CPECCBridge
