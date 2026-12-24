/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaFourMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Tutte]
   utility: none
   digest: Edge counts force small matchings on thirteen vertices, including after edge deletion. -/

import Mathlib.Tactic.IntervalCases
import D5.S3.Combinatorics.Graph.Coloring.WellHuedTutteExposure
import D5.S3.Combinatorics.Graph.Coloring.YoshidaMatchingRobustness

/-! Edge counts force small matchings on thirteen vertices, including after edge deletion. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey

open SimpleGraph Set

variable {V : Type*}

private theorem complete_edge_count [Fintype V] :
    (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
  classical
  rw [← Set.fintypeCard_eq_ncard, card_edgeSet, card_edgeFinset_top_eq_card_choose_two]

/-- Identifying one representative from each component to a common vertex preserves
distinct edges. Every edge has a nonrepresentative endpoint that determines its component. -/
private theorem edges_le_choose_of_components [Fintype V] (H : SimpleGraph V) {q : ℕ}
    (hq : q ≤ Nat.card H.ConnectedComponent) :
    H.edgeSet.ncard ≤ (Fintype.card V - q + 1).choose 2 := by
  classical
  let root (c : H.ConnectedComponent) := c.nonempty_supp.choose
  have root_comp (c : H.ConnectedComponent) : H.connectedComponentMk (root c) = c :=
    c.nonempty_supp.choose_spec
  have root_inj : Function.Injective root :=
    fun c d h => (root_comp c).symm.trans ((congrArg H.connectedComponentMk h).trans (root_comp d))
  let roots := Set.range root
  have roots_card : roots.ncard = Nat.card H.ConnectedComponent :=
    Set.ncard_range_of_injective root_inj
  have root_eq {a b : V} (ha : a ∈ roots) (hb : b ∈ roots)
      (h : H.connectedComponentMk a = H.connectedComponentMk b) : a = b := by
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    rw [root_comp, root_comp] at h
    exact congrArg root h
  let f (x : V) : Option (↑(rootsᶜ) : Type _) :=
    if h : x ∈ roots then none else some ⟨x, h⟩
  have eq_of_nonroot {a b : V} (ha : a ∉ roots) (h : f a = f b) : a = b := by
    by_cases hb : b ∈ roots
    · simp [f, ha, hb] at h
    · simpa [f, ha, hb] using h
  have eq_right {a b c d : V} (hab : H.Adj a b) (hcd : H.Adj c d)
      (hac : a = c) (hbd : f b = f d) : b = d := by
    subst c
    by_cases hb : b ∈ roots
    · have hd : d ∈ roots := by
        by_contra hd
        simp [f, hb, hd] at hbd
      exact root_eq hb hd ((ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm.trans
        (ConnectedComponent.connectedComponentMk_eq_of_adj hcd))
    · exact eq_of_nonroot hb hbd
  have image_ne {a b : V} (h : H.Adj a b) : f a ≠ f b := by
    intro he
    by_cases ha : a ∈ roots
    · by_cases hb : b ∈ roots
      · exact h.ne (root_eq ha hb (ConnectedComponent.connectedComponentMk_eq_of_adj h))
      · exact h.ne (eq_of_nonroot hb he.symm).symm
    · exact h.ne (eq_of_nonroot ha he)
  have aligned {a b c d : V} (hab : H.Adj a b) (hcd : H.Adj c d)
      (hac : f a = f c) (hbd : f b = f d) : s(a, b) = s(c, d) := by
    by_cases ha : a ∈ roots
    · have hb : b ∉ roots := fun hb => image_ne hab (by simp [f, ha, hb])
      have h := eq_of_nonroot hb hbd
      rw [eq_right (H.adj_symm hab) (H.adj_symm hcd) h hac, h]
    · have h := eq_of_nonroot ha hac
      rw [eq_right hab hcd h hbd, h]
  let K : SimpleGraph (Option (↑(rootsᶜ) : Type _)) := ⊤
  let mapEdge : H.edgeSet → K.edgeSet := fun e =>
    ⟨Sym2.map f e.val, by
      obtain ⟨⟨a, b⟩, hab⟩ := e
      exact image_ne hab⟩
  have inj : Function.Injective mapEdge := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ he
    apply Subtype.ext
    have he' : s(f a, f b) = s(f c, f d) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact aligned hab hcd hac hbd
    · exact (aligned hab (H.adj_symm hcd) had hbc).trans Sym2.eq_swap
  have le := Nat.card_le_card_of_injective mapEdge inj
  let := Fintype.ofFinite (↑(rootsᶜ) : Type _)
  have hc := Set.ncard_add_ncard_compl roots
  rw [Nat.card_eq_fintype_card (α := V), roots_card, ← Nat.card_coe_set_eq (s := rootsᶜ),
    Nat.card_eq_fintype_card (α := ↑(rootsᶜ))] at hc
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at le
  exact le.trans (by
    dsimp [K]
    rw [complete_edge_count, Fintype.card_option]
    apply Nat.choose_mono
    omega)

private theorem deleted_edge_bound (H : SimpleGraph (Fin 13)) (S : Set (Fin 13))
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₄ : k ≤ 4)
    (hq : 15 - 2 * k + S.ncard ≤ ((⊤ : H.Subgraph).deleteVerts S).coe.oddComponents.ncard) :
    H.edgeSet.ncard ≤ (k - 1) * 13 - k.choose 2 := by
  classical
  let A := (⊤ : H.Subgraph).deleteVerts S
  let G := A.coe
  let : Fintype A.verts := Fintype.ofFinite _
  have hn : Fintype.card A.verts + S.ncard = 13 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    simpa [A, Subgraph.deleteVerts_verts, Set.compl_eq_univ_sdiff,
      Nat.card_eq_fintype_card, add_comm] using Set.ncard_add_ncard_compl S
  have hcomp : 15 - 2 * k + S.ncard ≤ Nat.card G.ConnectedComponent :=
    hq.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  choose root hroot using fun c : G.ConnectedComponent => c.nonempty_supp
  have hr : Function.Injective root :=
    fun c d h => hroot c |>.symm.trans ((congrArg G.connectedComponentMk h).trans (hroot d))
  have hle := Nat.card_le_card_of_injective root hr
  rw [Nat.card_eq_fintype_card (α := A.verts)] at hle
  have hs : S.ncard ≤ 3 := by omega
  have hinternal := edges_le_choose_of_components G hcomp
  let e : A.verts ↪ Fin 13 := Function.Embedding.subtype _
  let K := (⊤ : SimpleGraph A.verts).map e
  have hK : K.edgeSet.ncard = (Fintype.card A.verts).choose 2 := by
    dsimp [K]
    rw [edgeSet_map, Set.ncard_image_of_injective _ e.sym2Map.injective, complete_edge_count]
  have hcommon : H ⊓ K = G.map e := by
    ext x y
    simp only [inf_adj, K, map_adj]
    constructor
    · rintro ⟨hxy, u, v, _, rfl, rfl⟩
      refine ⟨u, v, ?_, rfl, rfl⟩
      exact Subgraph.deleteVerts_adj.mpr ⟨u.2.1, u.2.2, v.2.1, v.2.2, hxy⟩
    · rintro ⟨u, v, huv, rfl, rfl⟩
      have ha : A.Adj (e u) (e v) := huv
      exact ⟨ha.adj_sub, u, v, G.ne_of_adj huv, rfl, rfl⟩
  have hcommon_card : (H.edgeSet ∩ K.edgeSet).ncard = G.edgeSet.ncard := by
    rw [← edgeSet_inf, hcommon, edgeSet_map,
      Set.ncard_image_of_injective _ e.sym2Map.injective]
  have htop : (⊤ : SimpleGraph (Fin 13)).edgeSet.ncard = 78 := by
    rw [complete_edge_count]
    decide
  have hincident := Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left
    (edgeSet_mono (show H ≤ ⊤ from le_top)) (t := K.edgeSet))
  rw [Set.ncard_sdiff (edgeSet_mono (show K ≤ ⊤ from le_top)), htop, hK] at hincident
  have hpartition : H.edgeSet.ncard ≤ (H.edgeSet ∩ K.edgeSet).ncard +
      (H.edgeSet \ K.edgeSet).ncard := by
    have h := Set.ncard_union_le (H.edgeSet ∩ K.edgeSet) (H.edgeSet \ K.edgeSet)
    rwa [Set.inter_union_sdiff] at h
  have hbound := hpartition.trans (Nat.add_le_add (hcommon_card.le.trans hinternal) hincident)
  have hN : Fintype.card A.verts = 13 - S.ncard := by omega
  rw [hN] at hbound
  interval_cases k <;> interval_cases h : S.ncard <;>
    first | exact hbound.trans (by decide) | omega

/-- The edge threshold for a matching of size one through four on thirteen vertices. -/
theorem matching_of_edge_count_thirteen (H : SimpleGraph (Fin 13)) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₄ : k ≤ 4) (h : (k - 1) * 13 - k.choose 2 < H.edgeSet.ncard) :
    matchingGraph k ⊑ H := by
  classical
  by_contra hno
  let := Fintype.ofFinite H.Subgraph
  let matchings : Finset H.Subgraph := Finset.univ.filter Subgraph.IsMatching
  have hne : matchings.Nonempty := ⟨⊥, by simp [matchings, Subgraph.IsMatching]⟩
  obtain ⟨M, hm, hmax⟩ := Finset.exists_max_image matchings (fun M => M.edgeSet.ncard) hne
  have hmatch := (Finset.mem_filter.mp hm).2
  have hlt : M.edgeSet.ncard < k := Nat.lt_of_not_ge (fun hk => hno (copy_of_matching hmatch hk))
  obtain ⟨S, hS⟩ := WellHuedTutteExposure.exists_tight_odd_components H M hmatch rfl
    (fun N hN => hmax N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩))
  rw [Fintype.card_fin] at hS
  have := deleted_edge_bound H S hk₁ hk₄ (by omega)
  omega

/-- Thirty-four edges on thirteen vertices force four disjoint edges. -/
theorem fourMatching_of_edge_count (H : SimpleGraph (Fin 13)) (h : 34 ≤ H.edgeSet.ncard) :
    matchingGraph 4 ⊑ H :=
  matching_of_edge_count_thirteen H (k := 4) (by decide) (by decide) h

private theorem available_edge_count (R D : SimpleGraph (Fin 13)) :
    78 ≤ (availableColor R D true).edgeSet.ncard +
      (availableColor R D false).edgeSet.ncard + D.edgeSet.ncard := by
  classical
  have cover : (⊤ : SimpleGraph (Fin 13)).edgeSet ⊆
      ((availableColor R D true).edgeSet ∪ (availableColor R D false).edgeSet) ∪ D.edgeSet := by
    rintro ⟨a, b⟩ hab
    by_cases hd : D.Adj a b
    · exact Or.inr hd
    · apply Or.inl
      have hne : a ≠ b := hab
      by_cases hr : R.Adj a b
      · exact Or.inl ⟨hr, hd⟩
      · exact Or.inr ⟨⟨hne, hr⟩, hd⟩
  have h := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  rw [complete_edge_count, Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)

private theorem monochromatic_matching_of_count (R D : SimpleGraph (Fin 13))
    {k bound : ℕ} (hD : 2 * bound + D.edgeSet.ncard < 78)
    (force : ∀ H : SimpleGraph (Fin 13), bound < H.edgeSet.ncard → matchingGraph k ⊑ H) :
    ∃ b, matchingGraph k ⊑ availableColor R D b := by
  have h := available_edge_count R D
  by_cases hr : bound < (availableColor R D true).edgeSet.ncard
  · exact ⟨true, force _ hr⟩
  · exact ⟨false, force _ (by omega)⟩

/-- If the available edges exceed twice the one-color extremal bound, one available
color contains the required matching. -/
theorem matching_after_deletions_thirteen (R D : SimpleGraph (Fin 13)) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₄ : k ≤ 4)
    (hD : 2 * ((k - 1) * 13 - k.choose 2) + D.edgeSet.ncard < 78) :
    ∃ b, matchingGraph k ⊑ availableColor R D b :=
  monochromatic_matching_of_count R D hD (fun H => matching_of_edge_count_thirteen H hk₁ hk₄)

/-- Any eleven forbidden edges of a thirteen-vertex two-coloring leave a
monochromatic four-edge matching. -/
theorem fourMatching_after_eleven (R D : SimpleGraph (Fin 13)) (hD : D.edgeSet.ncard ≤ 11) :
    ∃ b, matchingGraph 4 ⊑ availableColor R D b :=
  monochromatic_matching_of_count R D (bound := 33) (by omega) fourMatching_of_edge_count

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
