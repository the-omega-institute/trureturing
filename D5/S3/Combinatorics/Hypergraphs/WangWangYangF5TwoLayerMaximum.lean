/- GID: D5/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The maximum total for two layers avoiding exactly two colors on F5 is the number of triples when n is at least six. -/

import D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic

/-! The sharp total for two layers avoiding an exactly-two-color F5 at order at least six. -/

namespace D5.S3.Combinatorics.Hypergraphs.WangWangYangF5TwoLayerMaximum

open ZhangThresholdIndependenceRefutation (KHypergraph)
open WangWangYangF5Refutation
open scoped BigOperators

private def firstEdge : Finset (Fin 5) := {0, 1, 2}
private def secondEdge : Finset (Fin 5) := {0, 1, 3}
private def thirdEdge : Finset (Fin 5) := {2, 3, 4}

/-- A support embedding certifies that none of its three selected edges is unused. -/
private theorem used_of_embedding {n : ℕ} {U : KHypergraph 3 (Fin n)}
    (f : Fin 5 ↪ Fin n) (h₁ : firstEdge.map f ∈ U.edges)
    (h₂ : secondEdge.map f ∈ U.edges) (h₃ : thirdEdge.map f ∈ U.edges)
    {e : Finset (Fin n)}
    (he : e = firstEdge.map f ∨ e = secondEdge.map f ∨ e = thirdEdge.map f) :
    e ∉ unusedEdges U := by
  classical
  intro h
  unfold unusedEdges at h
  exact (Finset.mem_filter.mp h).2 ⟨f, ⟨h₁, h₂, h₃⟩, he⟩

private def anchor : Finset (Fin 6) := {0, 1, 2}

private def pairLeft (j : Fin 3) : Fin 6 := ![3, 3, 4] j
private def pairRight (j : Fin 3) : Fin 6 := ![4, 5, 5] j

private def cell (p : Fin 3 × Fin 3) : Finset (Fin 6) :=
  {Fin.castAdd 3 p.1, pairLeft p.2, pairRight p.2}

private theorem cell_inj : Function.Injective cell := by
  change ∀ p q, cell p = cell q → p = q
  decide

private theorem cell_neighbors :
    (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
        (fun e => (anchor ∩ e).card = 1)) = Finset.univ.image cell := by
  decide

private def columnCopy (a b j : Fin 3) : Fin 5 → Fin 6 :=
  ![pairLeft j, pairRight j, Fin.castAdd 3 a, Fin.castAdd 3 b, Fin.castAdd 3 (0 - a - b)]

private theorem columnCopy_inj (a b j : Fin 3) (h : a ≠ b) :
    Function.Injective (columnCopy a b j) := by
  have h' : ∀ (a b j : Fin 3), a ≠ b →
      ∀ (r s : Fin 5), columnCopy a b j r = columnCopy a b j s → r = s := by
    decide
  exact fun _ _ => h' a b j h _ _

private theorem columnCopy_edges :
    ∀ a b j, a ≠ b →
      firstEdge.image (columnCopy a b j) = cell (a, j) ∧
      secondEdge.image (columnCopy a b j) = cell (b, j) ∧
      thirdEdge.image (columnCopy a b j) = anchor := by
  decide

private def blockCopy (i : Fin 3) : Fin 5 → Fin 6 :=
  ![Fin.castAdd 3 i, 3, 4, 5, Fin.castAdd 3 (i + 1)]

private theorem blockCopy_inj (i : Fin 3) : Function.Injective (blockCopy i) := by
  have h : ∀ (i : Fin 3) (r s : Fin 5), blockCopy i r = blockCopy i s → r = s := by
    decide
  exact fun _ _ => h i _ _

private theorem blockCopy_edges :
    ∀ i, firstEdge.image (blockCopy i) = cell (i, 0) ∧
      secondEdge.image (blockCopy i) = cell (i, 1) ∧
      thirdEdge.image (blockCopy i) = cell (i + 1, 2) := by
  decide

private def blockIndex (p : Fin 3 × Fin 3) : Fin 3 :=
  if p.2 = 2 then p.1 - 1 else p.1

private theorem block_fiber :
    ∀ i, (Finset.univ.filter fun p => blockIndex p = i) = {(i, 0), (i, 1), (i + 1, 2)} := by
  decide

private theorem block_card :
    ∀ i : Fin 3, ({(i, 0), (i, 1), (i + 1, 2)} : Finset (Fin 3 × Fin 3)).card = 3 := by
  decide

private def mappedCell {n : ℕ} (f : Fin 6 ↪ Fin n) : (Fin 3 × Fin 3) ↪ Finset (Fin n) :=
  ⟨fun p => (cell p).map f, fun _ _ h => cell_inj (Finset.map_injective f h)⟩

private theorem column_forbidden {n : ℕ} {U : KHypergraph 3 (Fin n)}
    (f : Fin 6 ↪ Fin n) (hu : anchor.map f ∈ unusedEdges U)
    {a b j : Fin 3} (hab : a ≠ b)
    (ha : mappedCell f (a, j) ∈ U.edges) (hb : mappedCell f (b, j) ∈ U.edges) :
    False := by
  classical
  let g : Fin 5 ↪ Fin 6 := ⟨columnCopy a b j, columnCopy_inj a b j hab⟩
  obtain ⟨h₁, h₂, h₃⟩ := columnCopy_edges a b j hab
  have map_first : firstEdge.map g = cell (a, j) := by
    rw [Finset.map_eq_image]
    exact h₁
  have map_second : secondEdge.map g = cell (b, j) := by
    rw [Finset.map_eq_image]
    exact h₂
  have map_third : thirdEdge.map g = anchor := by
    rw [Finset.map_eq_image]
    exact h₃
  have h₁' : firstEdge.map (g.trans f) ∈ U.edges := by
    rw [← Finset.map_map, map_first]
    exact ha
  have h₂' : secondEdge.map (g.trans f) ∈ U.edges := by
    rw [← Finset.map_map, map_second]
    exact hb
  have he : thirdEdge.map (g.trans f) = anchor.map f := by
    rw [← Finset.map_map, map_third]
  exact used_of_embedding (g.trans f) h₁' h₂' (he.symm ▸ Finset.mem_of_mem_filter _ hu)
    (Or.inr (Or.inr he.symm)) hu

private theorem block_forbidden {n : ℕ} {U : KHypergraph 3 (Fin n)}
    (f : Fin 6 ↪ Fin n) (i : Fin 3)
    (ha : mappedCell f (i, 0) ∈ unusedEdges U)
    (hb : mappedCell f (i, 1) ∈ unusedEdges U)
    (hc : mappedCell f (i + 1, 2) ∈ unusedEdges U) : False := by
  classical
  let g : Fin 5 ↪ Fin 6 := ⟨blockCopy i, blockCopy_inj i⟩
  obtain ⟨h₁, h₂, h₃⟩ := blockCopy_edges i
  have map_first : firstEdge.map (g.trans f) = mappedCell f (i, 0) := by
    rw [← Finset.map_map, Finset.map_eq_image g firstEdge]
    exact congrArg (Finset.map f) h₁
  have map_second : secondEdge.map (g.trans f) = mappedCell f (i, 1) := by
    rw [← Finset.map_map, Finset.map_eq_image g secondEdge]
    exact congrArg (Finset.map f) h₂
  have map_third : thirdEdge.map (g.trans f) = mappedCell f (i + 1, 2) := by
    rw [← Finset.map_map, Finset.map_eq_image g thirdEdge]
    exact congrArg (Finset.map f) h₃
  exact used_of_embedding (g.trans f)
    (map_first.symm ▸ Finset.mem_of_mem_filter _ ha)
    (map_second.symm ▸ Finset.mem_of_mem_filter _ hb)
    (map_third.symm ▸ Finset.mem_of_mem_filter _ hc) (Or.inl map_first.symm) ha

private theorem card_le_three_mul_of_fibers {α : Type*} (S : Finset α) (label : α → Fin 3)
    (k : ℕ) (h : ∀ i, (S.filter (fun p => label p = i)).card ≤ k) :
    S.card ≤ 3 * k := by
  classical
  simpa using
    (Finset.card_mul_le_card_mul (fun p i => label p = i)
      (s := S) (t := Finset.univ) (m := 1) (n := k)
      (fun p _ => Finset.card_pos.mpr ⟨label p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      (fun i _ => h i))

private theorem six_missing_cells {n : ℕ} {U : KHypergraph 3 (Fin n)}
    (f : Fin 6 ↪ Fin n) (hu : anchor.map f ∈ unusedEdges U) :
    6 ≤ (Finset.univ.filter fun p => mappedCell f p ∉ U.edges).card := by
  let S := Finset.univ.filter fun p => mappedCell f p ∈ U.edges
  have hS : S.card ≤ 3 := by
    simpa using card_le_three_mul_of_fibers S Prod.snd 1 (fun j => by
      apply Finset.card_le_one_iff.mpr
      rintro ⟨a, x⟩ ⟨b, y⟩ ha hb
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨ha, rfl⟩ := ha
      obtain ⟨hb, rfl⟩ := hb
      by_contra hne
      exact column_forbidden f hu (fun h => hne (by rw [h])) ha hb)
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun p => mappedCell f p ∈ U.edges)
  change S.card + _ = _ at hsum
  rw [Finset.card_univ, Fintype.card_prod] at hsum
  simp only [Fintype.card_fin] at hsum
  omega

private theorem at_most_six_unused_cells {n : ℕ} (U : KHypergraph 3 (Fin n))
    (f : Fin 6 ↪ Fin n) :
    (Finset.univ.filter fun p => mappedCell f p ∈ unusedEdges U).card ≤ 6 := by
  let S := Finset.univ.filter fun p => mappedCell f p ∈ unusedEdges U
  apply card_le_three_mul_of_fibers S blockIndex 2
  intro i
  have hsub : S.filter (fun p => blockIndex p = i) ⊆
      Finset.univ.filter (fun p => blockIndex p = i) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  rw [block_fiber] at hsub
  have hne : S.filter (fun p => blockIndex p = i) ≠ {(i, 0), (i, 1), (i + 1, 2)} := by
    intro h
    have inS (p : Fin 3 × Fin 3) (hp : p ∈ ({(i, 0), (i, 1), (i + 1, 2)} : Finset _)) :
        mappedCell f p ∈ unusedEdges U := by
      have hp' : p ∈ S.filter (fun p => blockIndex p = i) := h.symm ▸ hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp').1
      exact (Finset.mem_filter.mp hpS).2
    exact block_forbidden f i (inS _ (by simp)) (inS _ (by simp)) (inS _ (by simp))
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  rw [block_card] at hcard
  omega

private theorem mapped_neighbors {n : ℕ} (f : Fin 6 ↪ Fin n) :
    (((Finset.univ : Finset (Fin 6)).map f).powersetCard 3).filter
      (fun e => ((anchor.map f) ∩ e).card = 1) = Finset.univ.map (mappedCell f) := by
  rw [Finset.powersetCard_map, Finset.filter_map]
  change (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
    (fun e => ((anchor.map f) ∩ (e.map f)).card = 1)).map (Finset.mapEmbedding f).toEmbedding = _
  have hf : (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
      (fun e => ((anchor.map f) ∩ (e.map f)).card = 1)) =
      ((Finset.univ.powersetCard 3).filter (fun e => (anchor ∩ e).card = 1)) := by
    apply Finset.filter_congr
    intro e _
    rw [← Finset.map_inter, Finset.card_map]
  rw [hf, cell_neighbors]
  let g : (Fin 3 × Fin 3) ↪ Finset (Fin 6) := ⟨cell, cell_inj⟩
  have hg : Finset.univ.image cell = Finset.univ.map g :=
    (Finset.map_eq_image g _).symm
  rw [hg, Finset.map_map]
  rfl

private theorem anchor_map_castAdd :
    (Finset.univ : Finset (Fin 3)).map (Fin.castAddEmb 3) = anchor := by
  decide

private theorem exists_anchor_embedding {n : ℕ} {T e : Finset (Fin n)}
    (hT : T.card = 6) (he : e.card = 3) (heT : e ⊆ T) :
    ∃ f : Fin 6 ↪ Fin n, Finset.univ.map f = T ∧ anchor.map f = e := by
  have hd : (T \ e).card = 3 := by rw [Finset.card_sdiff_of_subset heT, hT, he]
  let left := (Finset.equivFinOfCardEq he).symm
  let right := (Finset.equivFinOfCardEq hd).symm
  let g : Fin 3 ⊕ Fin 3 → Fin n := Sum.elim (fun i => (left i).val) (fun j => (right j).val)
  have hg : Function.Injective g := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (left.injective (Subtype.ext h))
      | inr j =>
        change (left i).val = (right j).val at h
        exact False.elim ((Finset.mem_sdiff.mp (right j).property).2 (h ▸ (left i).property))
    | inr i =>
      cases b with
      | inl j =>
        change (right i).val = (left j).val at h
        exact False.elim ((Finset.mem_sdiff.mp (right i).property).2 (h.symm ▸ (left j).property))
      | inr j => exact congrArg Sum.inr (right.injective (Subtype.ext h))
  let f : Fin 6 ↪ Fin n := finSumFinEquiv.symm.toEmbedding.trans ⟨g, hg⟩
  have inl_apply (i : Fin 3) : f (Fin.castAdd 3 i) = (left i).val := by
    change g (finSumFinEquiv.symm (Fin.castAdd 3 i)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  refine ⟨f, Finset.eq_of_subset_of_card_le ?_ ?_, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hv
    change g (finSumFinEquiv.symm k) ∈ T
    cases (finSumFinEquiv (m := 3) (n := 3)).symm k with
    | inl i => exact heT (left i).property
    | inr i => exact (Finset.mem_sdiff.mp (right i).property).1
  · simp [hT]
  · rw [← anchor_map_castAdd, Finset.map_map]
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    change f (Fin.castAdd 3 i) ∈ e
    rw [inl_apply]
    exact (left i).property
  · have ha : anchor.card = 3 := by decide
    simp [ha, he]

private theorem card_neighbors_eq_grid {n : ℕ} (f : Fin 6 ↪ Fin n)
    (S : Finset (Finset (Fin n))) (hS : ∀ e ∈ S, e.card = 3) :
    (S.filter (fun e => e ⊆ Finset.univ.map f ∧ ((anchor.map f) ∩ e).card = 1)).card =
      (Finset.univ.filter fun p => mappedCell f p ∈ S).card := by
  have h : S.filter (fun e => e ⊆ Finset.univ.map f ∧ ((anchor.map f) ∩ e).card = 1) =
      ((((Finset.univ : Finset (Fin 6)).map f).powersetCard 3).filter
        (fun e => ((anchor.map f) ∩ e).card = 1)).filter (· ∈ S) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨he, hsub, hmeet⟩ => ⟨⟨⟨hsub, hS e he⟩, hmeet⟩, he⟩,
      fun ⟨⟨⟨hsub, _⟩, hmeet⟩, he⟩ => ⟨he, hsub, hmeet⟩⟩
  rw [h, mapped_neighbors, Finset.filter_map, Finset.card_map]
  rfl

/-- All triples missing from the ambient support. -/
private def missingEdges {n : ℕ} (U : KHypergraph 3 (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 3 \ U.edges

private theorem unused_uniform {n : ℕ} {U : KHypergraph 3 (Fin n)} {e : Finset (Fin n)}
    (he : e ∈ unusedEdges U) : e.card = 3 := by
  classical
  exact U.uniform e (Finset.mem_of_mem_filter _ he)

private theorem missing_uniform {n : ℕ} {U : KHypergraph 3 (Fin n)} {e : Finset (Fin n)}
    (he : e ∈ missingEdges U) : e.card = 3 :=
  (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2

private theorem six_missing_neighbors {n : ℕ} {U : KHypergraph 3 (Fin n)}
    {T e : Finset (Fin n)} (hT : T.card = 6) (heT : e ⊆ T) (he : e ∈ unusedEdges U) :
    6 ≤ ((missingEdges U).filter (fun m => m ⊆ T ∧ (e ∩ m).card = 1)).card := by
  obtain ⟨f, hfT, hfe⟩ := exists_anchor_embedding hT (unused_uniform he) heT
  rw [← hfT, ← hfe, card_neighbors_eq_grid f _ (fun _ => missing_uniform)]
  have hm (p : Fin 3 × Fin 3) : mappedCell f p ∈ missingEdges U ↔ mappedCell f p ∉ U.edges := by
    have hp : mappedCell f p ∈
        (((Finset.univ : Finset (Fin 6)).map f).powersetCard 3).filter
            (fun e => ((anchor.map f) ∩ e).card = 1) := by
      rw [mapped_neighbors]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
    have hp' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
    simp [missingEdges, hp']
  simp_rw [hm]
  exact six_missing_cells f (hfe.symm ▸ he)

private theorem at_most_six_unused_neighbors {n : ℕ} {U : KHypergraph 3 (Fin n)}
    {T m : Finset (Fin n)} (hT : T.card = 6) (hmT : m ⊆ T) (hm : m.card = 3) :
    ((unusedEdges U).filter (fun e => e ⊆ T ∧ (m ∩ e).card = 1)).card ≤ 6 := by
  classical
  obtain ⟨f, hfT, hfm⟩ := exists_anchor_embedding hT hm hmT
  rw [← hfT, ← hfm, card_neighbors_eq_grid f _ (fun _ => unused_uniform)]
  exact at_most_six_unused_cells U f

/-- Local comparison of globally unused and globally missing triples inside any six-set. -/
private theorem local_unused_le_missing {n : ℕ} (U : KHypergraph 3 (Fin n))
    (T : Finset (Fin n)) (hT : T.card = 6) :
    ((unusedEdges U).filter (· ⊆ T)).card ≤ ((missingEdges U).filter (· ⊆ T)).card := by
  classical
  let A := (unusedEdges U).filter (· ⊆ T)
  let M := (missingEdges U).filter (· ⊆ T)
  let r := fun (e m : Finset (Fin n)) => (e ∩ m).card = 1
  have lower : ∀ e ∈ A, 6 ≤ (M.bipartiteAbove r e).card := by
    intro e he
    obtain ⟨he, heT⟩ := Finset.mem_filter.mp he
    simpa only [M, Finset.bipartiteAbove, Finset.filter_filter, r] using
      six_missing_neighbors hT heT he
  have upper : ∀ m ∈ M, (A.bipartiteBelow r m).card ≤ 6 := by
    intro m hm
    obtain ⟨hm, hmT⟩ := Finset.mem_filter.mp hm
    simpa only [A, Finset.bipartiteBelow, Finset.filter_filter, r, Finset.inter_comm m] using
      at_most_six_unused_neighbors (U := U) hT hmT (missing_uniform hm)
  exact Nat.le_of_mul_le_mul_right (Finset.card_mul_le_card_mul r lower upper) (by decide)

/-- The total number of containing six-sets of a family of triples. -/
private theorem sum_count_six_sets {n : ℕ} (S : Finset (Finset (Fin n)))
    (hS : ∀ e ∈ S, e.card = 3) :
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, (S.filter (· ⊆ T)).card) =
      S.card * (n - 3).choose 3 := by
  classical
  let W := (Finset.univ : Finset (Fin n)).powersetCard 6
  let r := fun (e T : Finset (Fin n)) => e ⊆ T
  change (∑ T ∈ W, (S.bipartiteBelow r T).card) = _
  rw [← Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  calc
    (∑ e ∈ S, (W.bipartiteAbove r e).card) = ∑ _e ∈ S, (n - 3).choose 3 := by
      apply Finset.sum_congr rfl
      intro e he
      have he3 := hS e he
      simp [W, r, Finset.bipartiteAbove,
        Finset.card_filter_powersetCard_subset e Finset.univ 6 (Finset.subset_univ e)
          (he3.le.trans (by decide : 3 ≤ 6)), he3]
    _ = _ := by simp

/-- Every support at order at least six has at least as many missing triples as unused triples. -/
private theorem unused_le_missing {n : ℕ} (hn : 6 ≤ n) (U : KHypergraph 3 (Fin n)) :
    (unusedEdges U).card ≤ (missingEdges U).card := by
  classical
  have htotal :
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
        ((unusedEdges U).filter (· ⊆ T)).card) ≤
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
        ((missingEdges U).filter (· ⊆ T)).card) :=
    Finset.sum_le_sum fun T hT => local_unused_le_missing U T (Finset.mem_powersetCard.mp hT).2
  rw [sum_count_six_sets _ (fun _ => unused_uniform),
    sum_count_six_sets _ (fun _ => missing_uniform)] at htotal
  exact Nat.le_of_mul_le_mul_right htotal (Nat.choose_pos (by omega))

private theorem support_card_add_missing {n : ℕ} (U : KHypergraph 3 (Fin n)) :
    U.edges.card + (missingEdges U).card = n.choose 3 := by
  have hsub : U.edges ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 :=
    fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, U.uniform e he⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  simpa [missingEdges, Nat.add_comm] using hcard

/-- Upper bound for exactly two layers with no injective exactly-two-colored F5. -/
private theorem two_layer_upper {n : ℕ} (hn : 6 ≤ n)
    (H : Fin 2 → KHypergraph 3 (Fin n)) (hfree : ¬ HasTwoColoredF5 H) :
    (∑ i, (H i).edges.card) ≤ n.choose 3 := by
  let U : KHypergraph 3 (Fin n) :=
    ⟨(H 0).edges ∪ (H 1).edges, fun e he =>
      (Finset.mem_union.mp he).elim ((H 0).uniform e) ((H 1).uniform e)⟩
  have hmax := (fixedSupportMaximum U).2
    (show (∑ i, (H i).edges.card) ∈ _ from ⟨H, rfl, hfree, rfl⟩)
  calc
    (∑ i, (H i).edges.card) ≤ U.edges.card + (unusedEdges U).card := hmax
    _ ≤ U.edges.card + (missingEdges U).card := Nat.add_le_add_left (unused_le_missing hn U) _
    _ = n.choose 3 := support_card_add_missing U

private def completeThenEmpty (n : ℕ) : Fin 2 → KHypergraph 3 (Fin n) :=
  Fin.cases
    ⟨(Finset.univ : Finset (Fin n)).powersetCard 3, fun _ he => (Finset.mem_powersetCard.mp he).2⟩
    (fun _ => ⟨∅, fun _ he => (Finset.notMem_empty _ he).elim⟩)

/-- At order at least six the greatest feasible total is `n.choose 3`.
The complete first layer and the empty second layer attain it. -/
theorem two_layer_maximum {n : ℕ} (hn : 6 ≤ n) :
    IsGreatest {m : ℕ | ∃ H : Fin 2 → KHypergraph 3 (Fin n), ¬ HasTwoColoredF5 H ∧
      (∑ i, (H i).edges.card) = m} (n.choose 3) := by
  constructor
  · refine ⟨completeThenEmpty n, ?_, ?_⟩
    · rintro ⟨f, i, j, k, hcolors, hi, hj, hk⟩
      have zero_color (c : Fin 2) (e : Finset (Fin n)) (he : e ∈ (completeThenEmpty n c).edges) :
          c = 0 := by
        fin_cases c
        · rfl
        · exact (Finset.notMem_empty _ he).elim
      rw [zero_color i _ hi, zero_color j _ hj, zero_color k _ hk] at hcolors
      exact (by decide : ¬ ({0, 0, 0} : Finset (Fin 2)).card = 2) hcolors
    · rw [Fin.sum_univ_two]
      change ((Finset.univ : Finset (Fin n)).powersetCard 3).card + (∅ : Finset (Finset (Fin n))).card = _
      simp
  · rintro m ⟨H, hfree, rfl⟩
    exact two_layer_upper hn H hfree

end D5.S3.Combinatorics.Hypergraphs.WangWangYangF5TwoLayerMaximum
