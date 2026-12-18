/- GID: D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The Guo–Wu lower bound is attained for every admissible parameter pair by a connected bipartite graph. -/

import D5.S3.Combinatorics.Graph.ModularEdgeColoring.Coloring
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.RegularMatchings
import Mathlib.Logic.Equiv.Fin.Basic

/-! Guo–Wu Problem 5.2 (arXiv:2608.10687v1, p. 9).
GPT Pro supplied the cyclic construction and its regular-padding route. -/

set_option autoImplicit false

namespace GuoWu52

open Finset
open scoped Classical

noncomputable section

variable {R Y C : Type*}

/-- A simple graph on two disjoint named parts, with the prescribed cross adjacency. -/
private def crossGraph (adj : R → Y → Prop) : SimpleGraph (R ⊕ Y) where
  Adj
    | .inl x, .inr y => adj x y
    | .inr y, .inl x => adj x y
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro v h; cases v <;> exact h⟩

@[simp] private theorem crossGraph_adj_left (adj : R → Y → Prop) (x : R) (y : Y) :
    (crossGraph adj).Adj (.inl x) (.inr y) ↔ adj x y := Iff.rfl

@[simp] private theorem crossGraph_adj_right (adj : R → Y → Prop) (y : Y) (x : R) :
    (crossGraph adj).Adj (.inr y) (.inl x) ↔ adj x y := Iff.rfl

@[simp] private theorem crossGraph_adj_inl_inl (adj : R → Y → Prop) (x x' : R) :
    ¬ (crossGraph adj).Adj (.inl x) (.inl x') := id

@[simp] private theorem crossGraph_adj_inr_inr (adj : R → Y → Prop) (y y' : Y) :
    ¬ (crossGraph adj).Adj (.inr y) (.inr y') := id

private theorem crossGraph_connected (adj : R → Y → Prop) (x₀ : R)
    (h₀ : ∀ y, adj x₀ y) (hrow : ∀ x, ∃ y, adj x y) :
    (crossGraph adj).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl x₀, ?_⟩
  intro v
  cases v with
  | inl x =>
    obtain ⟨y, hy⟩ := hrow x
    exact ((crossGraph_adj_left adj x₀ y).2 (h₀ y)).reachable.trans
      ((crossGraph_adj_right adj y x).2 hy).reachable
  | inr y => exact ((crossGraph_adj_left adj x₀ y).2 (h₀ y)).reachable

/-- Each matching supplies the neighbors of one right vertex. -/
private def matchingGraph (E : Y → Finset (R × C)) : SimpleGraph (R ⊕ Y) :=
  crossGraph fun x y => ∃ c, (x, c) ∈ E y

variable (E : Y → Finset (R × C))

variable [DecidableEq R]

/-- The endpoints of an unordered cross edge select the color of its matched row. -/
private def matchingColor {q : ℕ} (palette : C ≃ Fin q) (defaultColor : Fin q) :
    (matchingGraph E).edgeSet → Fin q := fun edge =>
  let atPair (x : R) (y : Y) : Fin q :=
    let value := ∑ p ∈ (E y).filter (fun p => p.1 = x), (palette p.2).val
    ⟨value % q, Nat.mod_lt _ (Nat.zero_lt_of_lt defaultColor.isLt)⟩
  Sym2.lift (β := Fin q)
    ⟨(fun u v => match u, v with
      | .inl x, .inr y => atPair x y
      | .inr y, .inl x => atPair x y
      | _, _ => defaultColor),
      by intro u v; cases u <;> cases v <;> rfl⟩ edge.val

private theorem matchingColor_apply {q : ℕ} (palette : C ≃ Fin q) (defaultColor : Fin q)
    (hrow : ∀ y, Set.InjOn Prod.fst (↑(E y) : Set (R × C))) {x : R} {y : Y} {c : C}
    (hc : (x, c) ∈ E y) :
    matchingColor E palette defaultColor ⟨s(Sum.inl x, Sum.inr y), ⟨c, hc⟩⟩ = palette c := by
  have hfilter : (E y).filter (fun p => p.1 = x) = {(x, c)} := by
    ext p
    rw [mem_filter, mem_singleton]
    exact ⟨fun ⟨hp, hx⟩ => hrow y hp hc hx, fun h => h.symm ▸ ⟨hc, rfl⟩⟩
  unfold matchingColor
  rw [Sym2.lift_mk]
  apply Fin.ext
  change (∑ p ∈ (E y).filter (fun p => p.1 = x), (palette p.2).val) % q = (palette c).val
  rw [hfilter, sum_singleton, Nat.mod_eq_of_lt (palette c).isLt]

private theorem colorClass_matchingColor {q : ℕ} (palette : C ≃ Fin q) (defaultColor : Fin q)
    (hrow : ∀ y, Set.InjOn Prod.fst (↑(E y) : Set (R × C))) (c : C) :
    GuoWu.colorClass (matchingColor E palette defaultColor) (palette c) =
      crossGraph (fun x y => (x, c) ∈ E y) := by
  have hleft (x : R) (y : Y) :
      (GuoWu.colorClass (matchingColor E palette defaultColor) (palette c)).Adj
          (Sum.inl x) (Sum.inr y) ↔ (x, c) ∈ E y := by
    constructor
    · rintro ⟨⟨c', hc'⟩, hcolor⟩
      rw [matchingColor_apply E palette defaultColor hrow hc'] at hcolor
      exact palette.injective hcolor ▸ hc'
    · intro hc
      exact ⟨⟨c, hc⟩, matchingColor_apply E palette defaultColor hrow hc⟩
  ext u v
  cases u with
  | inl x =>
    cases v with
    | inl x' => exact ⟨fun h => (GuoWu.colorClass_le _ _ h).elim, False.elim⟩
    | inr y => exact hleft x y
  | inr y =>
    cases v with
    | inl x => rw [SimpleGraph.adj_comm]; exact hleft x y
    | inr y' => exact ⟨fun h => (GuoWu.colorClass_le _ _ h).elim, False.elim⟩

variable [Fintype R] [Fintype Y]

omit [DecidableEq R] in
private theorem crossGraph_degree_left (adj : R → Y → Prop) (x : R) :
    (crossGraph adj).degree (.inl x) = (univ.filter (adj x)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (crossGraph adj).neighborFinset (Sum.inl x) =
      (univ.filter (adj x)).map Function.Embedding.inr := by
    ext v
    cases v <;> simp
  rw [h, card_map]

omit [DecidableEq R] in
private theorem crossGraph_degree_right (adj : R → Y → Prop) (y : Y) :
    (crossGraph adj).degree (.inr y) = (univ.filter fun x => adj x y).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (crossGraph adj).neighborFinset (Sum.inr y) =
      (univ.filter fun x => adj x y).map Function.Embedding.inl := by
    ext v
    cases v <;> simp
  rw [h, card_map]

private theorem matchingGraph_degree_right
    (hrow : ∀ y, Set.InjOn Prod.fst (↑(E y) : Set (R × C))) (y : Y) :
    (matchingGraph E).degree (.inr y) = (E y).card := by
  rw [matchingGraph, crossGraph_degree_right]
  have h : (univ.filter fun x => ∃ c, (x, c) ∈ E y) = (E y).image Prod.fst := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨(x, c), hc, rfl⟩
    · rintro ⟨⟨x', c⟩, hc, rfl⟩
      exact ⟨c, hc⟩
  rw [h, card_image_of_injOn (hrow y)]

private theorem matchingColor_degree_left {q : ℕ} (palette : C ≃ Fin q) (defaultColor : Fin q)
    (hrow : ∀ y, Set.InjOn Prod.fst (↑(E y) : Set (R × C))) (x : R) (c : C) :
    (GuoWu.colorClass (matchingColor E palette defaultColor) (palette c)).degree (.inl x) =
      (univ.filter fun y => (x, c) ∈ E y).card := by
  rw [colorClass_matchingColor E palette defaultColor hrow c, crossGraph_degree_left]
  congr 1
  ext y
  simp only [mem_filter]

private theorem matchingColor_degree_right_le_one {q : ℕ} (palette : C ≃ Fin q) (defaultColor : Fin q)
    (hrow : ∀ y, Set.InjOn Prod.fst (↑(E y) : Set (R × C)))
    (hcol : ∀ y, Set.InjOn Prod.snd (↑(E y) : Set (R × C))) (y : Y) (c : C) :
    (GuoWu.colorClass (matchingColor E palette defaultColor) (palette c)).degree (.inr y) ≤ 1 := by
  rw [colorClass_matchingColor E palette defaultColor hrow c, crossGraph_degree_right]
  refine Finset.card_le_one.mpr ?_
  simp only [mem_filter, mem_univ, true_and]
  intro x hx x' hx'
  exact congrArg Prod.fst (hcol y hx hx' rfl)

end
end GuoWu52

namespace GuoWu52

open Finset
open scoped Classical

noncomputable section

abbrev Vertices (k t : ℕ) := Rows k t ⊕ Fin (2 * k)

/-- The left, right, and high-degree parts in the paper's notation. -/
def X (k t : ℕ) : Finset (Vertices k t) := univ.map Function.Embedding.inl

def Y (k t : ℕ) : Finset (Vertices k t) := univ.map Function.Embedding.inr

def A (k t : ℕ) : Finset (Vertices k t) :=
  univ.map (Function.Embedding.inl.trans Function.Embedding.inl)

/-- The palette in the bipartite specialization of Lemma 3.1. -/
def ceilingPalette (k t : ℕ) : ℕ := k + (t * (k - t) ⌈/⌉ (2 * k - t))

private theorem sParam_eq_ceilDiv {k t : ℕ} (ht : 0 < t) (htk : t < k) :
    sParam k t = t * (k - t) ⌈/⌉ (2 * k - t) := by
  have hd : 0 < 2 * k - t := by omega
  have hdq : 0 < ((2 * k - t : ℕ) : ℚ) := by exact_mod_cast hd
  have hle (s : ℕ) : sParam k t ≤ s ↔ t * (k - t) ≤ (2 * k - t) * s := by
    have hcast : sParam k t ≤ s ↔ (sParam k t : ℤ) ≤ (s : ℤ) := by norm_cast
    rw [hcast, sParam_ceiling htk.le, Int.ceil_le, Int.cast_natCast, div_le_iff₀ hdq]
    rw [mul_comm (s : ℚ), ← Nat.cast_mul, Nat.cast_le]
  apply le_antisymm
  · exact (hle _).2 ((ceilDiv_le_iff_le_mul hd).1 le_rfl)
  · exact (ceilDiv_le_iff_le_mul hd).2 ((hle _).1 le_rfl)

/-- Number the distinguished columns first, followed by the remaining columns. -/
private def ceilingPaletteEquiv {k t : ℕ} (ht : 0 < t) (htk : t < k) :
    Cols k t (rParam k t) ≃ Fin (ceilingPalette k t) :=
  finSumFinEquiv.trans (finCongr (by
    have hcard := col_card htk.le
    simpa [Cols, ceilingPalette, sParam_eq_ceilDiv ht htk] using hcard))

/-- The cyclic matrix is realized by one size-`k` matching for each vertex of `Y`. -/
private theorem exists_cyclic_matchings {k t : ℕ} (ht : 0 < t) (htk : t < k) :
    ∃ E : Fin (2 * k) → Finset (Rows k t × Cols k t (rParam k t)),
      (∀ y, (E y).card = k) ∧
      (∀ y, Set.InjOn Prod.fst (↑(E y) : Set (Rows k t × Cols k t (rParam k t))) ∧
        Set.InjOn Prod.snd (↑(E y) : Set (Rows k t × Cols k t (rParam k t)))) ∧
      (∀ x c, (univ.filter fun y => (x, c) ∈ E y).card = (witness k t ht htk).matrix x c) ∧
      (∀ (a : Fin t) y, ∃ c, (Sum.inl a, c) ∈ E y) := by
  let w := witness k t ht htk
  have htotal := w.intMatrix_total
  rw [show t + (k - t) = k by omega] at htotal
  obtain ⟨E, hcard, hinj, hentries, hfull, _⟩ :=
    Matrix.RegularPadding.exists_projected_matchings w.intMatrix (2 * k) k
      w.intMatrix_nonneg w.intMatrix_row w.intMatrix_col htotal
  refine ⟨E, hcard, hinj, ?_, ?_⟩
  · intro x c
    exact Int.ofNat_inj.mp (hentries x c).symm
  · intro a y
    refine hfull (.inl a) ?_ y
    unfold Witness.intMatrix
    rw [← Nat.cast_sum, w.high_sum]

private theorem X_card {k t : ℕ} (htk : t < k) : (X k t).card = 2 * k - t := by
  calc
    (X k t).card = Fintype.card (Rows k t) := by simp [X]
    _ = t + 2 * (k - t) := row_card
    _ = 2 * k - t := by omega

private theorem Y_card (k t : ℕ) : (Y k t).card = 2 * k := by simp [Y]

private theorem A_card (k t : ℕ) : (A k t).card = t := by simp [A]

private theorem parts_disjoint (k t : ℕ) :
    Disjoint (X k t : Set (Vertices k t)) (Y k t : Set (Vertices k t)) := by
  rw [Set.disjoint_left]
  intro v
  cases v <;> simp [X, Y]

private theorem parts_cover (k t : ℕ) : X k t ∪ Y k t = univ := by
  ext v
  cases v <;> simp [X, Y]

private theorem A_subset_X (k t : ℕ) : A k t ⊆ X k t := by
  intro v
  cases v <;> simp [A, X]

private theorem no_internal_edges_left {k t : ℕ} (G : SimpleGraph (Vertices k t))
    (hbip : G.IsBipartiteWith (X k t : Set _) (Y k t : Set _)) :
    (G.induce (X k t : Set _)).edgeFinset.card = 0 := by
  have hbot : G.induce (X k t : Set _) = ⊥ := by
    ext u v
    rw [SimpleGraph.induce_adj, SimpleGraph.bot_adj]
    exact ⟨fun hadj => Set.disjoint_left.mp hbip.disjoint v.property
      (hbip.mem_of_mem_adj u.property hadj), False.elim⟩
  apply card_eq_zero.mpr
  ext e
  simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty]
  rw [hbot]
  simp

/-- Guo–Wu Problem 5.2 for every admissible bipartite parameter pair.
The least palette is taken over colorings of the graph's unordered edge set. -/
theorem problem52_sharp_bipartite (k t : ℕ) (ht : 0 < t) (htk : t < k) :
    ∃ G : SimpleGraph (Vertices k t),
      G.Connected ∧
      G.IsBipartiteWith (X k t : Set _) (Y k t : Set _) ∧
      X k t ∪ Y k t = univ ∧
      (X k t).card = 2 * k - t ∧ (Y k t).card = 2 * k ∧
      (A k t).card = t ∧ A k t ⊆ X k t ∧
      (∀ v, G.degree v = if v ∈ A k t then 2 * k else k) ∧
      (G.induce (X k t : Set _)).edgeFinset.card = 0 ∧
      IsLeast {q : ℕ | ∃ φ : G.edgeSet → Fin q, GuoWu.IsModularEdgeColoring k φ}
        (ceilingPalette k t) := by
  have hk : 2 ≤ k := by omega
  let w := witness k t ht htk
  obtain ⟨E, hsize, hinj, hentries, hfull⟩ := exists_cyclic_matchings ht htk
  have hrow y := (hinj y).1
  have hcol y := (hinj y).2
  let G := matchingGraph E
  let palette := ceilingPaletteEquiv ht htk
  let defaultColor : Fin (ceilingPalette k t) := ⟨0, by unfold ceilingPalette; omega⟩
  let φ := matchingColor E palette defaultColor
  have hleft (x : Rows k t) (c : Cols k t (rParam k t)) :
      (GuoWu.colorClass φ (palette c)).degree (.inl x) = w.matrix x c := by
    rw [matchingColor_degree_left E palette defaultColor hrow x c]
    change _ = (witness k t ht htk).matrix x c
    rw [← hentries x c]
    congr 1
    ext y
    simp only [mem_filter]
  have hright (y : Fin (2 * k)) : G.degree (.inr y) = k :=
    (matchingGraph_degree_right E hrow y).trans (hsize y)
  have htotal (x : Rows k t) : G.degree (.inl x) = ∑ c, w.matrix x c := by
    rw [← GuoWu.sum_color_degrees φ]
    refine Fintype.sum_equiv palette.symm _ _ fun c => ?_
    have hc := hleft x (palette.symm c)
    rw [palette.apply_symm_apply c] at hc
    exact hc
  have hdeg (v : Vertices k t) : G.degree v = if v ∈ A k t then 2 * k else k := by
    rcases v with (a | b) | y
    · simp [A, htotal, w.high_sum]
    · simp [A, htotal, w.low_sum]
    · simp [A, hright]
  have hbip : G.IsBipartiteWith (X k t : Set _) (Y k t : Set _) := by
    refine ⟨parts_disjoint k t, ?_⟩
    intro u v huv
    cases u with
    | inl x =>
      cases v with
      | inl x' => exact (show False from huv).elim
      | inr y => exact Or.inl ⟨by simp [X], by simp [Y]⟩
    | inr y =>
      cases v with
      | inl x => exact Or.inr ⟨by simp [Y], by simp [X]⟩
      | inr y' => exact (show False from huv).elim
  have hconnected : G.Connected := by
    let a : Fin t := ⟨0, ht⟩
    apply crossGraph_connected _ (.inl a) (hfull a)
    intro x
    have hpos : 0 < G.degree (Sum.inl x) := by
      rw [hdeg]
      split <;> omega
    obtain ⟨v, hv⟩ := (SimpleGraph.degree_pos_iff_exists_adj G (Sum.inl x)).1 hpos
    cases v with
    | inl x' => exact (show False from hv).elim
    | inr y => exact ⟨y, hv⟩
  have hmod : GuoWu.IsModularEdgeColoring k φ := by
    intro v j
    let c := palette.symm j
    have hc : palette c = j := palette.apply_symm_apply j
    rw [← hc]
    cases v with
    | inl x =>
      rw [hleft]
      by_cases hx : w.matrix x c = 0
      · exact Or.inl hx
      · exact Or.inr (w.entry_mod x c (Nat.pos_of_ne_zero hx))
    | inr y =>
      have hle : (GuoWu.colorClass φ (palette c)).degree (.inr y) ≤ 1 :=
        matchingColor_degree_right_le_one E palette defaultColor hrow hcol y c
      have hsmall : (GuoWu.colorClass φ (palette c)).degree (.inr y) < k := by omega
      rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (show 1 < k by omega)]
      omega
  refine ⟨G, hconnected, hbip, parts_cover k t, X_card htk, Y_card k t, A_card k t,
    A_subset_X k t, hdeg, no_internal_edges_left G hbip, ⟨⟨φ, hmod⟩, ?_⟩⟩
  rintro q ⟨ψ, hψ⟩
  exact GuoWu.bipartite_lower_bound ψ (X k t) (Y k t) (A k t) hk
    (X_card htk) (Y_card k t) (A_card k t) (A_subset_X k t) hbip
    (fun v _ => hdeg v) (fun v hv => by
      have hn : v ∉ A k t := fun ha =>
        Set.disjoint_left.mp hbip.disjoint (A_subset_X k t ha) hv
      rw [hdeg, ite_eq_right hn]) hψ

end
end GuoWu52
