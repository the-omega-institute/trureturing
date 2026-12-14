/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A forced pair in a nine-uniform shadow imposes a replication product bound. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.PackingCommonMisses

/-! Intersection and union counting for maximum cliques in cooling shadows. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

def commonCore (F : Finset (Finset V)) : Finset V :=
  Finset.univ.filter fun x => ∀ A ∈ F, x ∈ A

private theorem mem_core {F : Finset (Finset V)} {x : V} :
    x ∈ commonCore F ↔ ∀ A ∈ F, x ∈ A := by
  simp [commonCore]

theorem maximum_clique_core_union (G : SimpleGraph V) (r : ℕ)
    (hfree : G.CliqueFree (r + 1)) (F : Finset (Finset V)) (hf : F.Nonempty)
    (hc : ∀ A ∈ F, G.IsClique (A : Set V) ∧ A.card = r) :
    2 * r ≤ (commonCore F).card + (F.biUnion id).card := by
  induction F using Finset.induction_on with
  | empty => simp at hf
  | @insert A F _ ih =>
    obtain ⟨hA, ha⟩ := hc A (Finset.mem_insert_self _ _)
    by_cases h : F.Nonempty
    · have ho : ∀ B ∈ F, G.IsClique (B : Set V) ∧ B.card = r :=
        fun B hb => hc B (Finset.mem_insert_of_mem hb)
      have old := ih h ho
      let S := commonCore F
      let U := F.biUnion id
      have cross : ∀ x ∈ S, ∀ y ∈ U, x ≠ y → G.Adj x y := by
        intro x hx y hy hne
        obtain ⟨B, hb, hyb⟩ := Finset.mem_biUnion.mp hy
        exact (ho B hb).1 (mem_core.mp hx B hb) hyb hne
      have hs : S ⊆ U := by
        obtain ⟨B, hb⟩ := h
        exact fun x hx => Finset.mem_biUnion.mpr ⟨B, hb, mem_core.mp hx B hb⟩
      let T := S ∪ (A ∩ U)
      have ht : G.IsClique (T : Set V) := by
        intro x hx y hy hne
        rcases Finset.mem_union.mp hx with hx | hx
        · exact cross x hx y ((Finset.mem_union.mp hy).elim
            (fun hys => hs hys) (fun hya => (Finset.mem_inter.mp hya).2)) hne
        · rcases Finset.mem_union.mp hy with hy | hy
          · exact (cross y hy x (Finset.mem_inter.mp hx).2 hne.symm).symm
          · exact hA (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne
      have hbound : T.card ≤ r := by
        by_contra! hgt
        obtain ⟨B, hb, hcard⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ T.card from hgt)
        exact hfree B ⟨fun _ hx _ hy hne => ht (hb hx) (hb hy) hne, hcard⟩
      have he : S ∩ (A ∩ U) = commonCore (insert A F) := by
        ext x
        simp only [Finset.mem_inter, mem_core, Finset.forall_mem_insert]
        exact ⟨fun z => ⟨z.2.1, mem_core.mp z.1⟩, fun z =>
          ⟨mem_core.mpr z.2, z.1, hs (mem_core.mpr z.2)⟩⟩
      have h1 := Finset.card_union_add_card_inter S (A ∩ U)
      rw [he] at h1
      have h2 := Finset.card_union_add_card_inter A U
      rw [Finset.biUnion_insert]
      change 2 * r ≤ (commonCore (insert A F)).card + (A ∪ U).card
      change 2 * r ≤ S.card + U.card at old
      change (S ∪ (A ∩ U)).card ≤ r at hbound
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      have he : commonCore ({A} : Finset (Finset V)) = A := by
        ext x
        simp [mem_core]
      simp [he, ha, two_mul]

theorem forced_core_product_112 {I : Type*} (hv : Fintype.card V = 112)
    (C : Finset I) (W : I → Finset V) (hk : ∀ i ∈ C, (W i).card = 11)
    (hl : ∀ ⦃i j : I⦄, i ∈ C → j ∈ C → i ≠ j → (W i ∩ W j).card ≤ 1)
    (F : Finset (Finset V)) (hn : ∀ A ∈ F, A.card = 9)
    (hsep : ∀ A ∈ F, ∀ i ∈ C, (A ∩ W i).card ≤ 1)
    (hfree : (packedGraph F id).CliqueFree 10)
    (x y : V) (hne : x ≠ y) (hx : ∃ A ∈ F, x ∈ A)
    (hforce : ∀ A ∈ F, x ∈ A → y ∈ A)
    (a b : ℕ) (ha : (C.filter fun i => x ∈ W i).card + a = 10)
    (hb : (C.filter fun i => y ∈ W i).card + b = 10) :
    6 ≤ (commonCore (F.filter fun A => x ∈ A)).card + a * b := by
  let P := F.filter fun A => x ∈ A
  obtain ⟨A, hA, hxA⟩ := hx
  have hp : P.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
  have hm := maximum_clique_core_union (packedGraph F id) 9 hfree P hp (by
    intro B hB
    have hf := (Finset.mem_filter.mp hB).1
    refine ⟨?_, hn B hf⟩
    intro u hu v hv' huv
    exact (packedGraph_adj_iff F id u v).mpr
      ⟨B, hf, hu, Finset.mem_erase.mpr ⟨huv.symm, hv'⟩⟩)
  have miss : ∀ B ∈ F, ∀ u ∈ B, ∀ v ∈ B, ¬ (packedGraph C W).Adj u v := by
    intro B hB u hu v hv' huv
    obtain ⟨i, hi, hui, hvi⟩ := (packedGraph_adj_iff C W u v).mp huv
    obtain ⟨hne', hvw⟩ := Finset.mem_erase.mp hvi
    exact hne' (Finset.card_le_one.mp (hsep B hB i hi)
      v (Finset.mem_inter.mpr ⟨hv', hvw⟩) u (Finset.mem_inter.mpr ⟨hu, hui⟩))
  have bound := packedGraph_common_misses_112 hv C W hk hl x y hne
    (miss A hA x hxA y (hforce A hA hxA)) (P.biUnion id) (by
      intro z hz
      obtain ⟨B, hB, hzB⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hf, hxB⟩ := Finset.mem_filter.mp hB
      exact ⟨miss B hf x hxB z hzB, miss B hf y (hforce B hf hxB) z hzB⟩) a b ha hb
  change 6 ≤ (commonCore P).card + a * b
  omega

end CPECCBridge
