/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/OneCut
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Minimum and equality classification for one cut vertex. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.Chains

/-! # Minimum and equality classification for one cut vertex -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open Finset SimpleGraph
open UnicyclicMinimization
open scoped Sym2

universe u

namespace Implementation

def oneCutLeft (n : ℕ) : ℕ := if n = 5 then 2 else 1

def oneCutRight (n : ℕ) : ℕ := n - 1 - oneCutLeft n

theorem one_cut_chain_parameters {n : ℕ} (hn : 3 ≤ n) :
    let p := oneCutLeft n
    let q := oneCutRight n
    (chain p 0 q).Connected ∧ Nat.card (ChainVertex p 0 q) = n ∧
      cutCount (chain p 0 q) = 1 ∧
      (connectedSetCount (chain p 0 q) : ℚ) = bundleScore 1 (oneCutParts (n - 1)) := by
  dsimp only
  have hp : 1 ≤ oneCutLeft n := by unfold oneCutLeft; split <;> decide
  have hq : 1 ≤ oneCutRight n := by unfold oneCutRight oneCutLeft; split <;> omega
  obtain ⟨hconn, hcard, hcut, hscore⟩ := chain_parameters hp hq 0
  refine ⟨hconn, hcard.trans ?_, hcut, hscore.trans ?_⟩
  · unfold oneCutRight oneCutLeft
    split <;> omega
  · by_cases hs : n ≤ 5
    · rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;>
        norm_num [oneCutLeft, oneCutRight, oneCutParts, bundleScore, triangular, penalty]
    · have hL : oneCutLeft n = 1 := by simp [oneCutLeft, show n ≠ 5 by omega]
      have hR : oneCutRight n = n - 1 - 1 := by simp [oneCutRight, hL]
      simp only [hL, hR, oneCutParts, ite_eq_right (show ¬ n - 1 ≤ 4 by omega)]
      rw [one_cut_two_part_score]
      norm_num [penalty, show n - 1 - 1 ≠ 2 by omega, triangular]
      ring

private theorem starGraph_of_adj_to_center {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (r : V) (h : ∀ ⦃v w⦄, G.Adj v w → v = r ∨ w = r) :
    G = starGraph r := by
  have root_adj (v : V) (hv : v ≠ r) : G.Adj v r := by
    let : Nontrivial V := ⟨v, r, hv⟩
    obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact (h hvw).resolve_left hv ▸ hvw
  ext v w
  rw [starGraph_adj]
  refine ⟨fun e => ⟨e.ne, h e⟩, ?_⟩
  rintro ⟨hne, rfl | rfl⟩
  · exact (root_adj w hne.symm).symm
  · exact root_adj v hne

private theorem small_gadget_chain_zero_star {p q : ℕ}
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : 1 ≤ q) (hq' : q ≤ 2) :
    chain p 0 q = starGraph (Sum.inl (gadgetRoot p)) := by
  let j := joinAt (gadgetRoot p) (gadgetRoot q)
  change j.graph (gadget p) (gadget q) = _
  apply starGraph_of_adj_to_center (chain_parameters hp hq 0).1
  intro v w h
  change ((gadget p).map j.left).Adj v w ∨ ((gadget q).map j.right).Adj v w at h
  have hj : j.left j.a = Sum.inl (gadgetRoot p) := rfl
  rcases h with h | h
  · obtain ⟨v', w', hvw, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    rw [gadget_eq_star_of_small hp hp', starGraph_adj] at hvw
    rcases hvw.2 with h | h
    · exact Or.inl ((congrArg j.left h).trans hj)
    · exact Or.inr ((congrArg j.left h).trans hj)
  · obtain ⟨v', w', hvw, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    rw [gadget_eq_star_of_small hq hq', starGraph_adj] at hvw
    have hright : j.right j.b = Sum.inl (gadgetRoot p) := j.root_eq.symm.trans hj
    rcases hvw.2 with h | h
    · exact Or.inl ((congrArg j.right h).trans hright)
    · exact Or.inr ((congrArg j.right h).trans hright)

private theorem one_cut_flower_structure {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : cutCount G = 1) :
    ∃ r : V, InTwoBags D.bag r ∧ (∀ i, D.IsLeafAt r i) ∧ D.flower r = Set.univ := by
  classical
  let := Fintype.ofFinite (actualCuts D)
  have hs : Fintype.card (actualCuts D) = 1 := by
    rw [← Nat.card_eq_fintype_card, show Nat.card (actualCuts D) = cutCount G from
      Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun v => (D.cut_iff v).symm)), hc]
  obtain ⟨r, hr⟩ := Fintype.card_eq_one_iff.mp hs
  have hall (i : D.Index) : D.IsLeafAt r.val i := by
    obtain ⟨v, hv⟩ := block_contains_cut D hG r i
    refine ⟨hr v ▸ hv, ?_⟩
    rintro ⟨v, w, hne, _, _, hv, hw⟩
    exact hne (congrArg Subtype.val ((hr ⟨v, hv⟩).trans (hr ⟨w, hw⟩).symm))
  refine ⟨r, r.property, hall, Set.eq_univ_of_forall ?_⟩
  intro v
  let : Nontrivial V := ⟨by
    obtain ⟨i, j, hne, hi, hj⟩ := r.property
    let : Nontrivial (D.bag i) := Finite.one_lt_card_iff_nontrivial.mp (D.block i).card
    obtain ⟨a, b, hne⟩ := exists_pair_ne (D.bag i)
    exact ⟨a, b, fun h => hne (Subtype.ext h)⟩⟩
  obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  obtain ⟨i, hv, _⟩ := D.cover_edge hw
  exact Set.mem_insert_of_mem _ ⟨i, hall i, hv⟩

private theorem one_cut_large_iso {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (r : V)
    (hblocks : ∀ i, D.IsLeafAt r i) [Fintype {i // D.IsLeafAt r i}]
    {q : ℕ} (hq : 4 ≤ q) (hparts : (flowerParts D r).Perm [1, q])
    (htight : ∀ i : {i // D.IsLeafAt r i}, Nat.card (D.bag i.val) = 2 ∨
      Nonempty (cycleGraph (Nat.card (D.bag i.val)) ≃g G.induce (D.bag i.val))) :
    Nonempty (G ≃g chain 1 0 q) := by
  classical
  let I := {i // D.IsLeafAt r i}
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (hparts.mem_iff.mpr (by simp : 1 ∈ [1, q]))
  obtain ⟨j, _, hj⟩ := List.mem_map.mp (hparts.mem_iff.mpr (by simp : q ∈ [1, q]))
  change Nat.card (D.bag i.val) - 1 = 1 at hi
  change Nat.card (D.bag j.val) - 1 = q at hj
  have hic : Nat.card (D.bag i.val) = 2 := by omega
  have hjc : Nat.card (D.bag j.val) = q + 1 := by omega
  have hij : i ≠ j := fun h => by rw [h] at hi; omega
  have hlen : Nat.card I = 2 := by
    rw [Nat.card_eq_fintype_card]
    simpa [flowerParts] using hparts.length_eq
  have only (k : I) : k = i ∨ k = j := by
    obtain ⟨b, _, hb⟩ := (Nat.card_eq_two_iff' i).mp hlen
    by_cases hk : k = i
    · exact Or.inl hk
    · exact Or.inr ((hb k hk).trans (hb j hij.symm).symm)
  let B := D.bag i.val
  let C := D.bag j.val
  let a : B := ⟨r, i.property.1⟩
  let b : C := ⟨r, j.property.1⟩
  have hC := (htight j).resolve_left (by omega)
  rw [hjc] at hC
  obtain ⟨eC, heC⟩ := cycle_iso_gadget_at_root b (by omega : 3 ≤ q) hC
  have hB : G.induce B = starGraph a := by
    apply starGraph_of_adj_to_center (D.block i.val).connected a
    intro x y hxy
    by_contra hn
    obtain ⟨_, _, only⟩ := (Nat.card_eq_two_iff' a).mp hic
    exact hxy.ne ((only x (fun h => hn (Or.inl h))).trans
      (only y (fun h => hn (Or.inr h))).symm)
  have hE : Nat.card (GadgetVertex 1) = 2 := gadgetPath_card 1 0
  obtain ⟨e⟩ := Finite.card_eq.mp (hic.trans hE.symm)
  let f := e.trans (Equiv.swap (e a) (gadgetRoot 1))
  have hf : f a = gadgetRoot 1 := by simp [f]
  let eB : G.induce B ≃g gadget 1 :=
    { toEquiv := f
      map_rel_iff' := by
        intro x y
        change (gadget 1).Adj (f x) (f y) ↔ (G.induce B).Adj x y
        rw [gadget_eq_star_of_small (by decide) (by decide), hB, ← hf]
        simp only [starGraph_adj, f.injective.eq_iff, ne_eq] }
  let F := eB.symm.toEquiv.toEmbedding.trans (Function.Embedding.subtype B)
  let H := eC.symm.toEquiv.toEmbedding.trans (Function.Embedding.subtype C)
  have hF : F (gadgetRoot 1) = r := by
    change (eB.symm (gadgetRoot 1)).val = r
    rw [show eB.symm (gadgetRoot 1) = a from eB.symm_apply_eq.mpr hf.symm]
  have hH : H (gadgetRoot q) = r := by
    change (eC.symm (gadgetRoot q)).val = r
    rw [show eC.symm (gadgetRoot q) = b from eC.symm_apply_eq.mpr heC.symm]
  have in_bag {v w : V} (hvw : G.Adj v w) :
      (v ∈ B ∧ w ∈ B) ∨ (v ∈ C ∧ w ∈ C) := by
    obtain ⟨k, hv, hw⟩ := D.cover_edge hvw
    change (v ∈ D.bag i.val ∧ w ∈ D.bag i.val) ∨
      (v ∈ D.bag j.val ∧ w ∈ D.bag j.val)
    rcases only ⟨k, hblocks k⟩ with hk | hk
    · have he : k = i.val := congrArg Subtype.val hk
      exact Or.inl ⟨he ▸ hv, he ▸ hw⟩
    · have he : k = j.val := congrArg Subtype.val hk
      exact Or.inr ⟨he ▸ hv, he ▸ hw⟩
  have hcover (v : V) : v ∈ Set.range F ∪ Set.range H := by
    let : Nontrivial (GadgetVertex 1) := gadgetPath_nontrivial (by decide : 1 ≤ 1) 0
    let : Nontrivial V := F.injective.nontrivial
    obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    rcases in_bag hw with ⟨hv, _⟩ | ⟨hv, _⟩
    · exact Or.inl ⟨eB ⟨v, hv⟩, congrArg Subtype.val (eB.symm_apply_apply _)⟩
    · exact Or.inr ⟨eC ⟨v, hv⟩, congrArg Subtype.val (eC.symm_apply_apply _)⟩
  have hseam (x : GadgetVertex 1) (y : GadgetVertex q) (hxy : F x = H y) :
      x = gadgetRoot 1 ∧ y = gadgetRoot q := by
    have hv : F x = r := by
      by_contra hn
      have he := D.eq_index_of_mem_pair hn (eB.symm x).property i.property.1
        (hxy.symm ▸ (eC.symm y).property) j.property.1
      exact hij (Subtype.ext he)
    exact ⟨F.injective (hv.trans hF.symm), H.injective (hxy.symm.trans (hv.trans hH.symm))⟩
  have hedges : G = (gadget 1).map F ⊔ (gadget q).map H := by
    ext v w
    simp only [SimpleGraph.sup_adj, SimpleGraph.map_adj]
    constructor
    · intro h
      rcases in_bag h with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · exact Or.inl ⟨eB ⟨v, hv⟩, eB ⟨w, hw⟩, eB.map_rel_iff.mpr h,
          congrArg Subtype.val (eB.symm_apply_apply _),
          congrArg Subtype.val (eB.symm_apply_apply _)⟩
      · exact Or.inr ⟨eC ⟨v, hv⟩, eC ⟨w, hw⟩, eC.map_rel_iff.mpr h,
          congrArg Subtype.val (eC.symm_apply_apply _),
          congrArg Subtype.val (eC.symm_apply_apply _)⟩
    · rintro (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩)
      · exact eB.symm.map_rel_iff.mpr h
      · exact eC.symm.map_rel_iff.mpr h
  obtain ⟨eG⟩ := joinAt_iso_of_cover _ _ F H (hF.trans hH.symm) hseam hcover hedges
  exact ⟨eG.symm⟩

/-- Section 4, one cut. The minimum is attained exactly by the indicated chain. -/
private theorem one_cut_minimum {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Nat.card V) (hc : cutCount G = 1) :
    let n := Nat.card V
    bundleScore 1 (oneCutParts (n - 1)) ≤ (connectedSetCount G : ℚ) ∧
      ((connectedSetCount G : ℚ) = bundleScore 1 (oneCutParts (n - 1)) ↔
        Nonempty (G ≃g chain (oneCutLeft n) 0 (oneCutRight n))) := by
  classical
  dsimp only
  let n := Nat.card V
  obtain ⟨D⟩ := BlockIncidence.exists_blockIncidence hG (by omega : 2 ≤ Nat.card V)
  obtain ⟨r, hr, hblocks, hF⟩ := one_cut_flower_structure D hG hc
  let : Finite D.Index := D.finiteIndex
  let I := {i // D.IsLeafAt r i}
  let := Fintype.ofFinite I
  let P := flowerParts D r
  let eF : G.induce (D.flower r) ≃g G := hF.symm ▸ G.induceUnivIso
  have ⟨hmass, hparts⟩ := flowerParts_spec D hr
  rw [Nat.card_congr eF.toEquiv] at hmass
  have hlen : 2 ≤ P.length := by
    change 2 ≤ (flowerParts D r).length
    simp only [flowerParts, List.length_map, Finset.length_toList, Finset.card_univ]
    obtain ⟨i, j, hij, _, _⟩ := hr
    exact Fintype.one_lt_card_iff.mpr ⟨⟨i, hblocks i⟩, ⟨j, hblocks j⟩,
      fun h => hij (congrArg Subtype.val h)⟩
  have hnorm := one_cut_bundle_normalization P hparts hlen
  change P.sum = n - 1 at hmass
  rw [hmass] at hnorm
  have hb := induced_flower_bundle D hr (by norm_num : (0 : ℚ) < 1)
  dsimp only at hb
  have hscore : flowerScore D r 1 = (connectedSetCount G : ℚ) := by
    rw [← connectedSetCount_iso eF, connectedSetCount_split _ ⟨r, Set.mem_insert _ _⟩]
    push_cast
    simp [flowerScore, add_comm]
  rw [hscore] at hb
  refine ⟨hnorm.1.trans hb.1, ?_⟩
  constructor
  · intro he
    have htight := le_antisymm (he.le.trans hnorm.1) hb.1
    have hP := hnorm.2.mp (htight.symm.trans he)
    by_cases hs : n ≤ 5
    · have hP' : P.Perm (List.replicate (n - 1) 1) := by
        simpa [oneCutParts, show n - 1 ≤ 4 by omega] using hP
      have hcards (i : I) : Nat.card (D.bag i.val) = 2 := by
        have hmem : Nat.card (D.bag i.val) - 1 ∈ P :=
          List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        have := List.eq_of_mem_replicate (hP'.mem_iff.mp hmem)
        omega
      have hg : G = starGraph r := by
        apply starGraph_of_adj_to_center hG r
        intro v w hvw
        obtain ⟨i, hv, hw⟩ := D.cover_edge hvw
        by_contra h
        have hrv : r ≠ v := fun he => h (Or.inl he.symm)
        have he := two_vertex_bag_eq_pair D (hcards ⟨i, hblocks i⟩) (hblocks i).1 hv hrv
        rw [he] at hw
        exact (Set.mem_insert_iff.mp hw).elim (fun hw => h (Or.inr hw))
          (fun hw => hvw.ne (Set.mem_singleton_iff.mp hw).symm)
      have hp : 1 ≤ oneCutLeft n ∧ oneCutLeft n ≤ 2 := by unfold oneCutLeft; split <;> decide
      have hq : 1 ≤ oneCutRight n ∧ oneCutRight n ≤ 2 := by
        unfold oneCutRight oneCutLeft
        split <;> omega
      have hstar := small_gadget_chain_zero_star hp.1 hp.2 hq.1 hq.2
      have hcard := (one_cut_chain_parameters hn).2.1
      obtain ⟨e⟩ := Finite.card_eq.mp hcard.symm
      let a : ChainVertex (oneCutLeft n) 0 (oneCutRight n) := Sum.inl (gadgetRoot (oneCutLeft n))
      let f := e.trans (Equiv.swap (e r) a)
      have hf : f r = a := by simp [f]
      refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
      intro v w
      change (chain (oneCutLeft n) 0 (oneCutRight n)).Adj (f v) (f w) ↔ G.Adj v w
      rw [hg, hstar, ← show f r = Sum.inl (gadgetRoot (oneCutLeft n)) from hf]
      simp only [starGraph_adj, f.injective.eq_iff, ne_eq]
    · have hL : oneCutLeft n = 1 := by simp [oneCutLeft, show n ≠ 5 by omega]
      have hR : oneCutRight n = n - 1 - 1 := by simp [oneCutRight, hL]
      rw [hL, hR]
      exact one_cut_large_iso D hG r hblocks (by omega)
        (by simpa [oneCutParts, show ¬ n - 1 ≤ 4 by omega] using hP) (hb.2.2 htight)
  · rintro ⟨e⟩
    rw [connectedSetCount_iso e]
    exact (one_cut_chain_parameters hn).2.2.2

def oneCutMinimumScore (n : ℕ) : ℕ :=
  if n = 3 then 6 else if n = 4 then 11 else if n = 5 then 20 else 3 * (n - 1).choose 2 + 3

theorem one_cut_minimum_score {n : ℕ} (hn : 3 ≤ n) :
    bundleScore 1 (oneCutParts (n - 1)) = (oneCutMinimumScore n : ℚ) := by
  by_cases hs : n ≤ 5
  · rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;>
      norm_num [oneCutMinimumScore, oneCutParts, bundleScore, triangular]
  · simp only [oneCutMinimumScore, ite_eq_right (show n ≠ 3 by omega),
      ite_eq_right (show n ≠ 4 by omega), ite_eq_right (show n ≠ 5 by omega),
      oneCutParts, ite_eq_right (show ¬ n - 1 ≤ 4 by omega)]
    rw [one_cut_two_part_score]
    push_cast [Nat.cast_choose_two, Nat.cast_sub (show 1 ≤ n - 1 by omega)]
    unfold triangular
    ring

/-- The one-cut minimum and all equality cases, using the paper's chain parameters. -/
theorem one_cut_classification {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Nat.card V) (hc : cutCount G = 1) :
    let n := Nat.card V
    oneCutMinimumScore n ≤ connectedSetCount G ∧
      (connectedSetCount G = oneCutMinimumScore n ↔
        Nonempty (G ≃g chain (oneCutLeft n) 0 (oneCutRight n))) := by
  have h := one_cut_minimum hG hn hc
  dsimp only at h ⊢
  rw [one_cut_minimum_score hn] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
