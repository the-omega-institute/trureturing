/- GID: D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Exact removable-matching criterion for complete joins. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin

/-! # Removable matchings in complete joins

The criterion for the complete-join case of Hwang–Kim, arXiv:2609.06918v2,
Conjecture 5.4, depends only on the interior graph. In the sufficiency direction,
a spanning-tree exchange gives two disjoint interior edges that can be removed
together. The remaining matching edges pair the hubs with unused interior
vertices of degree at least two. In the converse, deleting all hubs recovers
interior connectivity after removing the interior part of the matching.
-/

@[expose] public section

set_option autoImplicit false

open SimpleGraph
open scoped Finset

namespace D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin

variable {V W : Type*}

/-- Retain each factor's edges and add all edges between the two factors. -/
def completeJoin (H : SimpleGraph V) (T : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (H ⊕g T) ⊔ completeBipartiteGraph V W

/-- A vertex-disjoint set of `size` edges whose removal leaves a graph connected
after any further deletion of at most `budget` vertices. -/
def IsRemovableMatching (G : SimpleGraph W) (M : Finset (Sym2 W)) (size budget : ℕ) : Prop :=
  (↑M : Set (Sym2 W)) ⊆ G.edgeSet ∧ #M = size ∧
    (↑M : Set (Sym2 W)).Pairwise (fun e f => ∀ x, x ∈ e → x ∉ f) ∧
    ∀ D : Finset W, #D ≤ budget → ((G.deleteEdges M).induce {x | x ∉ D}).Connected

/-- The vertices of the graph with at least two neighbors. -/
noncomputable def degreeTwoVertices [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    Finset V := by
  classical
  exact Finset.univ.filter (fun v => 2 ≤ H.degree v)

private theorem completeJoin_adj_inl_inl {H : SimpleGraph V} {T : SimpleGraph W} {v w : V} :
    (completeJoin H T).Adj (.inl v) (.inl w) ↔ H.Adj v w := by
  simp [completeJoin, completeBipartiteGraph]

private theorem completeJoin_adj_inr_inr {H : SimpleGraph V} {T : SimpleGraph W} {i j : W} :
    (completeJoin H T).Adj (.inr i) (.inr j) ↔ T.Adj i j := by
  simp [completeJoin, completeBipartiteGraph]

private theorem completeJoin_adj_inl_inr {H : SimpleGraph V} {T : SimpleGraph W} {v : V} {i : W} :
    (completeJoin H T).Adj (.inl v) (.inr i) := by
  simp [completeJoin, completeBipartiteGraph]

private theorem completeJoin_adj_inr_inl {H : SimpleGraph V} {T : SimpleGraph W} {i : W} {v : V} :
    (completeJoin H T).Adj (.inr i) (.inl v) :=
  completeJoin_adj_inl_inr.symm

section

variable {H T : SimpleGraph V}

private theorem connected_delete_pair_of_spanning {e f : Sym2 V}
    (hTH : T ≤ H) (hT : T.Connected) (he : e ∉ T.edgeSet) (hf : f ∉ T.edgeSet) :
    (H.deleteEdges {e, f}).Connected := by
  apply hT.mono
  rw [← edgeSet_subset_edgeSet, edgeSet_deleteEdges]
  intro g hg
  refine ⟨edgeSet_mono hTH hg, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨fun h => he (h ▸ hg), fun h => hf (h ▸ hg)⟩

private theorem exists_two_outside_tree [Fintype V] [DecidableRel H.Adj]
    (hTH : T ≤ H) (hT : T.IsTree) (hsize : Fintype.card V + 1 ≤ #H.edgeFinset) :
    ∃ e f : Sym2 V, e ∈ H.edgeSet ∧ e ∉ T.edgeSet ∧
      f ∈ H.edgeSet ∧ f ∉ T.edgeSet ∧ e ≠ f := by
  classical
  have hcard := hT.card_edgeFinset
  have hsub : T.edgeFinset ⊆ H.edgeFinset := edgeFinset_mono hTH
  have hdiff := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp (by omega :
    1 < #(H.edgeFinset \ T.edgeFinset))
  simp only [Finset.mem_sdiff, mem_edgeFinset] at he hf
  exact ⟨e, f, he.1, he.2, hf.1, hf.2, hef⟩

private theorem exchange_shared_endpoint {x a b : V}
    (hTH : T ≤ H) (hT : T.Connected) (hxa : H.Adj x a)
    (hxaT : ¬ T.Adj x a) (hxbT : ¬ T.Adj x b)
    (hab : a ≠ b) (hdepth : T.dist a x ≤ T.dist b x) :
    ∃ y, T.Adj a y ∧ (∀ v, v ∈ s(a, y) → v ∉ s(x, b)) ∧
      (H.deleteEdges {s(a, y), s(x, b)}).Connected := by
  -- Follow the shortest tree path from a toward the root x.
  obtain ⟨p, hp, hlen⟩ := hT.exists_path_of_dist a x
  have hax := hxa.ne.symm
  cases p with
  | nil => exact (hax rfl).elim
  | @cons _ y _ hay q =>
    have hq := (Walk.cons_isPath_iff hay q).mp hp
    have hqdist := length_eq_dist_of_subwalk hlen (q.isSubwalk_cons hay)
    have hlen' : q.length + 1 = T.dist a x := hlen
    have hyx : y ≠ x := fun h => hxaT (h ▸ hay.symm)
    have hyb : y ≠ b := by
      intro h
      subst b
      omega
    have hdis : ∀ v, v ∈ s(a, y) → v ∉ s(x, b) := by
      intro v hv hw
      simp only [Sym2.mem_iff] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with h | h <;> contradiction
    refine ⟨y, hay, hdis, ?_⟩
    let U := T ⊔ edge x a
    have hTU : T ≤ U := le_sup_left
    have hUH : U ≤ H := sup_le hTH ((edge_le_iff (G := H)).mpr (Or.inr hxa))
    -- The tail avoids a, so it survives deletion of the parent edge.
    have htail : (T.deleteEdges {s(a, y)}).Reachable y x :=
      reachable_deleteEdges_iff_exists_walk.mpr
        ⟨q, fun he => hq.2 (q.fst_mem_support_of_mem_edges he)⟩
    have hchord : (U.deleteEdges {s(a, y)}).Adj a x := by
      have hEU : edge x a ≤ U := le_sup_right
      refine deleteEdges_adj.mpr ⟨hEU ?_, ?_⟩
      · exact (adj_edge (s := x) (t := a)).mpr ⟨Sym2.eq_swap, hax⟩
      · simpa only [Set.mem_singleton_iff, Sym2.congr_right] using hyx.symm
    have hdetour : (U.deleteEdges {s(a, y)}).Reachable a y :=
      hchord.reachable.trans (htail.mono (deleteEdges_mono hTU)).symm
    have hexchange : (U.deleteEdges {s(a, y)}).Connected :=
      (hT.mono hTU).preconnected.connected_deleteEdges_of_not_isBridge
        (fun hbridge => isBridge_iff.mp hbridge hdetour)
    apply connected_delete_pair_of_spanning ((deleteEdges_le _).trans hUH) hexchange
    · simp [edgeSet_deleteEdges]
    · intro h
      rw [edgeSet_deleteEdges] at h
      have hxbedge : s(x, b) ∈ U.edgeSet := h.1
      change s(x, b) ∈ (T ⊔ edge x a).edgeSet at hxbedge
      rw [edgeSet_sup, Set.mem_union, edgeSet_edge_of_ne hxa.ne] at hxbedge
      rcases hxbedge with h | h
      · exact hxbT ((mem_edgeSet (G := T)).mp h)
      · apply hab.symm
        simpa only [Set.mem_singleton_iff, Sym2.congr_right] using h

/-- A connected graph with at least one more edge than vertices has two disjoint edges
whose simultaneous deletion preserves connectedness. -/
private theorem exists_disjoint_edges_connected_delete_of_card [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hH : H.Connected) (hsize : Fintype.card V + 1 ≤ #H.edgeFinset) :
    ∃ e f : Sym2 V, e ∈ H.edgeSet ∧ f ∈ H.edgeSet ∧
      (∀ v, v ∈ e → v ∉ f) ∧ (H.deleteEdges {e, f}).Connected := by
  classical
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  obtain ⟨e, f, he, heT, hf, hfT, hef⟩ := exists_two_outside_tree hTH hT hsize
  by_cases hmeet : ∃ v, v ∈ e ∧ v ∈ f
  · obtain ⟨x, hx, hx'⟩ := hmeet
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hx'
    have hxa : H.Adj x a := (mem_edgeSet (G := H)).mp he
    have hxb : H.Adj x b := (mem_edgeSet (G := H)).mp hf
    have hab : a ≠ b := fun h => hef (congrArg (fun t => s(x, t)) h)
    have hxaT : ¬ T.Adj x a := fun h => heT ((mem_edgeSet (G := T)).mpr h)
    have hxbT : ¬ T.Adj x b := fun h => hfT ((mem_edgeSet (G := T)).mpr h)
    rcases le_total (T.dist a x) (T.dist b x) with hdepth | hdepth
    · obtain ⟨y, hay, hd, hc⟩ :=
        exchange_shared_endpoint hTH hT.connected hxa hxaT hxbT hab hdepth
      exact ⟨s(a, y), s(x, b), (mem_edgeSet (G := H)).mpr (hTH hay), hf, hd, hc⟩
    · obtain ⟨y, hby, hd, hc⟩ :=
        exchange_shared_endpoint hTH hT.connected hxb hxbT hxaT hab.symm hdepth
      exact ⟨s(b, y), s(x, a), (mem_edgeSet (G := H)).mpr (hTH hby), he, hd, hc⟩
  · exact ⟨e, f, he, hf, fun v hv hv' => hmeet ⟨v, hv, hv'⟩,
      connected_delete_pair_of_spanning hTH hT.connected heT hfT⟩

end

variable {V : Type*} {r : ℕ}

/-- The two induced graphs and a specified set of edges between them. -/
private def sumWithCross (H : SimpleGraph V) (T : SimpleGraph (Fin r))
    (cross : V → Fin r → Prop) : SimpleGraph (V ⊕ Fin r) where
  Adj x y := match x, y with
    | .inl v, .inl w => H.Adj v w
    | .inl v, .inr i => cross v i
    | .inr i, .inl v => cross v i
    | .inr i, .inr j => T.Adj i j
  symm := by
    constructor
    rintro (v | i) (w | j) h
    · exact H.adj_symm h
    · exact h
    · exact h
    · exact T.adj_symm h
  loopless := by
    constructor
    rintro (v | i)
    · exact H.irrefl
    · exact T.irrefl

private theorem connected_iff_root {W : Type*} {G : SimpleGraph W} :
    G.Connected ↔ ∃ v, ∀ w, G.Reachable v w := by
  constructor
  · intro h
    obtain ⟨v⟩ := h.nonempty
    exact ⟨v, h.preconnected v⟩
  · rintro ⟨v, h⟩
    let : Nonempty W := ⟨v⟩
    exact ⟨fun u w => (h u).symm.trans (h w)⟩

private theorem exists_outside [Fintype V] {B : Finset V}
    (hB : #B < Fintype.card V) : ∃ v, v ∉ B := by
  classical
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  rw [Finset.card_univ] at h
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < #(Finset.univ \ B) by omega)
  exact ⟨v, (Finset.mem_sdiff.mp hv).2⟩

/-- A connected interior with two neighbors at each omitted spoke endpoint
survives every deletion of at most one vertex per hub. -/
private theorem connected_induce_after_spokes [Fintype V]
    (K : SimpleGraph V) (T : SimpleGraph (Fin r)) (p : Fin r ↪ V)
    (hK : K.Connected) (hV : r + 4 ≤ Fintype.card V)
    (hNeighbors : ∀ i, ∃ a b, a ≠ b ∧ K.Adj (p i) a ∧ K.Adj (p i) b)
    (D : Finset (V ⊕ Fin r)) (hD : #D ≤ r) :
    ((sumWithCross K T (fun v i => v ≠ p i)).induce
      {x | x ∉ D}).Connected := by
  classical
  let S : Set (V ⊕ Fin r) := {x | x ∉ D}
  let G := (sumWithCross K T (fun v i => v ≠ p i)).induce S
  let left (v : V) (hv : Sum.inl v ∉ D) : S := ⟨Sum.inl v, hv⟩
  let hub (i : Fin r) (hi : Sum.inr i ∉ D) : S := ⟨Sum.inr i, hi⟩
  have spoke {v : V} {i : Fin r} {hv : Sum.inl v ∉ D} {hi : Sum.inr i ∉ D}
      (h : v ≠ p i) : G.Reachable (left v hv) (hub i hi) :=
    (show G.Adj (left v hv) (hub i hi) from h).reachable
  change G.Connected
  by_cases hHub : ∃ i : Fin r, Sum.inr i ∉ D
  · obtain ⟨i, hi⟩ := hHub
    apply connected_iff_root.mpr
    refine ⟨hub i hi, ?_⟩
    by_cases hOther : ∃ j : Fin r, j ≠ i ∧ Sum.inr j ∉ D
    · obtain ⟨j, hji, hj⟩ := hOther
      -- Any two hubs can be joined through a surviving interior vertex.
      have hubs (k : Fin r) (hk : Sum.inr k ∉ D) :
          G.Reachable (hub i hi) (hub k hk) := by
        let B : Finset V := insert (p i) (insert (p k) D.toLeft)
        have hB : #B ≤ #D.toLeft + 2 := by
          dsimp [B]
          have h₁ := Finset.card_insert_le (a := p i) (s := insert (p k) D.toLeft)
          have h₂ := Finset.card_insert_le (a := p k) (s := D.toLeft)
          omega
        have hLeft := D.card_toLeft_le
        obtain ⟨v, hv⟩ := exists_outside (B := B) (by omega)
        change v ∉ insert (p i) (insert (p k) D.toLeft) at hv
        simp only [Finset.mem_insert, Finset.mem_toLeft, not_or] at hv
        exact (spoke (hv := hv.2.2) (hi := hi) hv.1).symm.trans
          (spoke (hv := hv.2.2) (hi := hk) hv.2.1)
      rintro ⟨v | k, hv⟩
      · by_cases hvi : v = p i
        · have hvj : v ≠ p j := fun h => hji (p.injective (h.symm.trans hvi))
          exact (hubs j hj).trans (spoke (hv := hv) (hi := hj) hvj).symm
        · exact (spoke (hv := hv) (hi := hi) hvi).symm
      · exact hubs k hv
    · -- All other hubs have been deleted, leaving room for at most one left deletion.
      have hRight : r - 1 ≤ #D.toRight := by
        have hSub : (Finset.univ.erase i) ⊆ D.toRight := by
          intro j hj
          have hji := (Finset.mem_erase.mp hj).1
          exact Finset.mem_toRight.mpr (by
            by_contra h
            exact hOther ⟨j, hji, h⟩)
        have hCard := Finset.card_le_card hSub
        simpa using hCard
      have hpos : 0 < r := Nat.zero_lt_of_lt i.isLt
      have hSplit := D.card_toLeft_add_card_toRight
      have hLeft : #D.toLeft ≤ 1 := by omega
      rintro ⟨v | k, hv⟩
      · by_cases hvp : v = p i
        · subst v
          obtain ⟨a, b, hab, ha, hb⟩ := hNeighbors i
          have hSurvive : ∃ w, K.Adj (p i) w ∧ Sum.inl w ∉ D := by
            by_cases haD : Sum.inl a ∈ D
            · refine ⟨b, hb, ?_⟩
              intro hbD
              have hTwo := Finset.one_lt_card.mpr
                ⟨a, Finset.mem_toLeft.mpr haD, b, Finset.mem_toLeft.mpr hbD, hab⟩
              omega
            · exact ⟨a, ha, haD⟩
          obtain ⟨w, hw, hwD⟩ := hSurvive
          exact (spoke (hv := hwD) (hi := hi) hw.ne.symm).symm.trans
            (show G.Adj (left w hwD) (left (p i) hv) from hw.symm).reachable
        · exact (spoke (hv := hv) (hi := hi) hvp).symm
      · have hki : k = i := by
          by_contra h
          exact hOther ⟨k, h, hv⟩
        subst k
        exact Reachable.rfl
  · -- The deletion budget is exhausted by deleting every hub.
    have hRight : D.toRight = Finset.univ := by
      ext i
      simp only [Finset.mem_toRight, Finset.mem_univ, iff_true]
      by_contra hi
      exact hHub ⟨i, hi⟩
    have hSplit := D.card_toLeft_add_card_toRight
    rw [hRight, Finset.card_univ, Fintype.card_fin] at hSplit
    have hLeft : ∀ v : V, Sum.inl v ∉ D := by
      intro v hv
      have hPos := Finset.card_pos.mpr ⟨v, Finset.mem_toLeft.mpr hv⟩
      omega
    let lift : K →g G :=
      { toFun := fun v => left v (hLeft v)
        map_rel' := fun h => h }
    obtain ⟨v, hReach⟩ := connected_iff_root.mp hK
    apply connected_iff_root.mpr
    refine ⟨lift v, ?_⟩
    rintro ⟨w | i, hw⟩
    · exact (hReach w).map lift
    · exact (hHub ⟨i, hw⟩).elim

private def spokeEdge (p : Fin r ↪ V) (i : Fin r) : Sym2 (V ⊕ Fin r) :=
  s(Sum.inl (p i), Sum.inr i)

private theorem spokeEdge_injective (p : Fin r ↪ V) : Function.Injective (spokeEdge p) := by
  intro i j h
  simpa [spokeEdge, Sym2.eq_iff] using (show spokeEdge p i = spokeEdge p j from h)

/-- The two interior edges and the omitted spoke at each hub. -/
private noncomputable def chosenEdges (p : Fin r ↪ V) (e f : Sym2 V) :
    Finset (Sym2 (V ⊕ Fin r)) := by
  classical
  exact insert (e.map Sum.inl) (insert (f.map Sum.inl) (Finset.univ.image (spokeEdge p)))

private theorem mem_chosenEdges_iff {p : Fin r ↪ V} {e f : Sym2 V} {g : Sym2 (V ⊕ Fin r)} :
    g ∈ chosenEdges p e f ↔ g = e.map Sum.inl ∨ g = f.map Sum.inl ∨ ∃ i, spokeEdge p i = g := by
  classical
  simp [chosenEdges]

private theorem inl_ne_spoke (p : Fin r ↪ V) (e : Sym2 V) (i : Fin r) :
    e.map Sum.inl ≠ spokeEdge p i := by
  refine e.inductionOn ?_
  intro v w
  simp [spokeEdge]

private theorem delete_chosenEdges_eq (H : SimpleGraph V) (T : SimpleGraph (Fin r))
    (p : Fin r ↪ V) (e f : Sym2 V) :
    (completeJoin H T).deleteEdges (chosenEdges p e f) =
      sumWithCross (H.deleteEdges {e, f}) T (fun v i => v ≠ p i) := by
  ext (v | i) (w | j)
  all_goals
    rw [deleteEdges_adj]
    simp only [Finset.mem_coe, mem_chosenEdges_iff]
  · refine e.inductionOn ?_
    intro a b
    refine f.inductionOn ?_
    intro c d
    rw [completeJoin_adj_inl_inl]
    change (_ ∧ _) ↔ (H.deleteEdges {s(a, b), s(c, d)}).Adj v w
    rw [deleteEdges_adj]
    simp [spokeEdge]
  · refine e.inductionOn ?_
    intro a b
    refine f.inductionOn ?_
    intro c d
    change (_ ∧ _) ↔ v ≠ p j
    simp [completeJoin_adj_inl_inr, spokeEdge, eq_comm]
  · refine e.inductionOn ?_
    intro a b
    refine f.inductionOn ?_
    intro c d
    change (_ ∧ _) ↔ w ≠ p i
    simp [completeJoin_adj_inr_inl, spokeEdge, eq_comm]
  · refine e.inductionOn ?_
    intro a b
    refine f.inductionOn ?_
    intro c d
    change (_ ∧ _) ↔ T.Adj i j
    simp [completeJoin_adj_inr_inr, spokeEdge]

private theorem interior_ne {e f : Sym2 V} (hd : ∀ v, v ∈ e → v ∉ f) : e ≠ f := by
  intro h
  subst f
  exact e.inductionOn (fun a b h => h a (by simp [Sym2.mem_iff]) (by simp [Sym2.mem_iff])) hd

private theorem chosenEdges_card (p : Fin r ↪ V) {e f : Sym2 V} (hef : e ≠ f) :
    #(chosenEdges p e f) = r + 2 := by
  classical
  have hOuter : e.map (Sum.inl : V → V ⊕ Fin r) ∉
      insert (f.map Sum.inl) (Finset.univ.image (spokeEdge p)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨fun h => hef (Sym2.map.injective Sum.inl_injective h),
      fun i h => inl_ne_spoke p e i h.symm⟩
  have hInner : f.map (Sum.inl : V → V ⊕ Fin r) ∉ Finset.univ.image (spokeEdge p) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i h => inl_ne_spoke p f i h.symm
  unfold chosenEdges
  rw [Finset.card_insert_of_notMem hOuter, Finset.card_insert_of_notMem hInner,
    Finset.card_image_of_injective _ (spokeEdge_injective p), Finset.card_univ, Fintype.card_fin]

private theorem chosenEdges_subset (H : SimpleGraph V) (T : SimpleGraph (Fin r))
    (p : Fin r ↪ V) {e f : Sym2 V} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet) :
    (↑(chosenEdges p e f) : Set (Sym2 (V ⊕ Fin r))) ⊆ (completeJoin H T).edgeSet := by
  have left {g : Sym2 V} (hg : g ∈ H.edgeSet) :
      g.map Sum.inl ∈ (completeJoin H T).edgeSet := by
    refine g.inductionOn ?_ hg
    intro a b hab
    exact (mem_edgeSet (G := completeJoin H T)).mpr
      (completeJoin_adj_inl_inl.mpr ((mem_edgeSet (G := H)).mp hab))
  intro g hg
  rcases mem_chosenEdges_iff.mp hg with rfl | rfl | ⟨i, rfl⟩
  · exact left he
  · exact left hf
  · exact (mem_edgeSet (G := completeJoin H T)).mpr completeJoin_adj_inl_inr

private theorem chosenEdges_pairwise (p : Fin r ↪ V) {e f : Sym2 V}
    (hd : ∀ v, v ∈ e → v ∉ f) (hp : ∀ i, p i ∉ e ∧ p i ∉ f) :
    (↑(chosenEdges p e f) : Set (Sym2 (V ⊕ Fin r))).Pairwise (fun g g' => ∀ x, x ∈ g → x ∉ g') := by
  have lift_disjoint {a b : Sym2 V} (hab : ∀ v, v ∈ a → v ∉ b) :
      ∀ x : V ⊕ Fin r, x ∈ a.map Sum.inl → x ∉ b.map Sum.inl := by
    intro x hx hy
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hx
    obtain ⟨w, hw, heq⟩ := Sym2.mem_map.mp hy
    exact hab v hv (Sum.inl.inj heq ▸ hw)
  have lift_spoke {a : Sym2 V} {i : Fin r} (ha : p i ∉ a) :
      ∀ x, x ∈ a.map Sum.inl → x ∉ spokeEdge p i := by
    intro x hx hy
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hx
    have h : v = p i := by simpa [spokeEdge, Sym2.mem_iff] using hy
    exact ha (h ▸ hv)
  have spokes {i j : Fin r} (hij : i ≠ j) :
      ∀ x, x ∈ spokeEdge p i → x ∉ spokeEdge p j := by
    rintro (v | k) hx hy
    · have hi : v = p i := by simpa [spokeEdge, Sym2.mem_iff] using hx
      have hj : v = p j := by simpa [spokeEdge, Sym2.mem_iff] using hy
      exact hij (p.injective (hi.symm.trans hj))
    · have hi : k = i := by simpa [spokeEdge, Sym2.mem_iff] using hx
      have hj : k = j := by simpa [spokeEdge, Sym2.mem_iff] using hy
      exact hij (hi.symm.trans hj)
  intro g hg g' hg' hne
  rcases mem_chosenEdges_iff.mp hg with rfl | rfl | ⟨i, rfl⟩
  · rcases mem_chosenEdges_iff.mp hg' with rfl | rfl | ⟨j, rfl⟩
    · exact (hne rfl).elim
    · exact lift_disjoint hd
    · exact lift_spoke (hp j).1
  · rcases mem_chosenEdges_iff.mp hg' with rfl | rfl | ⟨j, rfl⟩
    · exact fun x hx hy => lift_disjoint hd x hy hx
    · exact (hne rfl).elim
    · exact lift_spoke (hp j).2
  · rcases mem_chosenEdges_iff.mp hg' with rfl | rfl | ⟨j, rfl⟩
    · exact fun x hx hy => lift_spoke (hp i).1 x hy hx
    · exact fun x hx hy => lift_spoke (hp i).2 x hy hx
    · exact spokes (fun h => hne (congrArg (spokeEdge p) h))

/-- A given interior matching extends by one spoke per hub. -/
private theorem extend_interior_matching [Fintype V] (H : SimpleGraph V) (T : SimpleGraph (Fin r))
    (p : Fin r ↪ V) {e f : Sym2 V} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet)
    (hd : ∀ v, v ∈ e → v ∉ f) (hK : (H.deleteEdges {e, f}).Connected)
    (hp : ∀ i, p i ∉ e ∧ p i ∉ f) (hV : r + 4 ≤ Fintype.card V)
    (hNeighbors : ∀ i, ∃ a b, a ≠ b ∧ H.Adj (p i) a ∧ H.Adj (p i) b) :
    let M := chosenEdges p e f
    IsRemovableMatching (completeJoin H T) M (r + 2) r := by
  dsimp only [IsRemovableMatching]
  refine ⟨chosenEdges_subset H T p he hf, chosenEdges_card p (interior_ne hd),
    chosenEdges_pairwise p hd hp, fun D hD => ?_⟩
  rw [delete_chosenEdges_eq]
  apply connected_induce_after_spokes _ T p hK hV _ D hD
  have retain (i : Fin r) {v : V} (hv : H.Adj (p i) v) :
      (H.deleteEdges {e, f}).Adj (p i) v := by
    refine deleteEdges_adj.mpr ⟨hv, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have hmem : p i ∈ s(p i, v) := by simp [Sym2.mem_iff]
    exact ⟨fun h => (hp i).1 (h ▸ hmem), fun h => (hp i).2 (h ▸ hmem)⟩
  intro i
  obtain ⟨a, b, hab, ha, hb⟩ := hNeighbors i
  exact ⟨a, b, hab, retain i ha, retain i hb⟩

@[simp]
private theorem mem_degreeTwoVertices [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    v ∈ degreeTwoVertices H ↔ 2 ≤ H.degree v := by
  classical
  simp [degreeTwoVertices]

private theorem choose_spokes [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {e f : Sym2 V} (hDeg : r + 4 ≤ #(degreeTwoVertices H)) :
    ∃ p : Fin r ↪ V, ∀ i, (p i ∉ e ∧ p i ∉ f) ∧ 2 ≤ H.degree (p i) := by
  classical
  let B := e.toFinset ∪ f.toFinset
  let A := degreeTwoVertices H \ B
  have hEdge (g : Sym2 V) : #g.toFinset ≤ 2 := by
    rw [Sym2.card_toFinset]
    split <;> omega
  have hB : #B ≤ 4 := by
    have hUnion := Finset.card_union_le e.toFinset f.toFinset
    have he := hEdge e
    have hf := hEdge f
    change #(e.toFinset ∪ f.toFinset) ≤ 4
    omega
  have hBound : #(degreeTwoVertices H) ≤ #A + #B :=
    Finset.card_le_card_sdiff_add_card
  have hEnough : Fintype.card (Fin r) ≤ #A := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨p, hp⟩ := Function.Embedding.exists_of_card_le_finset hEnough
  refine ⟨p, fun i => ?_⟩
  have hpi : p i ∈ A := hp ⟨i, rfl⟩
  simpa [A, B, and_comm] using hpi

/-- Sufficiency of the complete-join criterion in #43731. -/
private theorem exists_removable_matching_completeJoin [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (T : SimpleGraph (Fin r))
    (hH : H.Connected) (hSize : Fintype.card V + 1 ≤ #H.edgeFinset)
    (hDeg : r + 4 ≤ #(degreeTwoVertices H)) :
    ∃ M : Finset (Sym2 (V ⊕ Fin r)),
      IsRemovableMatching (completeJoin H T) M (r + 2) r := by
  classical
  obtain ⟨e, f, he, hf, hd, hK⟩ := exists_disjoint_edges_connected_delete_of_card H hH hSize
  obtain ⟨p, hp⟩ := choose_spokes (e := e) (f := f) H hDeg
  have hV : r + 4 ≤ Fintype.card V := hDeg.trans (Finset.card_le_univ _)
  refine ⟨chosenEdges p e f, extend_interior_matching H T p he hf hd hK
    (fun i => (hp i).1) hV ?_⟩
  intro i
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < #(H.neighborFinset (p i)) from
    (hp i).2)
  exact ⟨a, b, hab, (H.mem_neighborFinset _ _).mp ha, (H.mem_neighborFinset _ _).mp hb⟩

/-- All vertices incident to the selected edges. -/
private noncomputable def matchingEndpoints {W : Type*} (M : Finset (Sym2 W)) : Finset W := by
  classical
  exact M.biUnion Sym2.toFinset

@[simp]
private theorem mem_matchingEndpoints {W : Type*} {M : Finset (Sym2 W)} {x : W} :
    x ∈ matchingEndpoints M ↔ ∃ e ∈ M, x ∈ e := by
  classical
  simp [matchingEndpoints]

private theorem card_matchingEndpoints {W : Type*} (G : SimpleGraph W)
    (M : Finset (Sym2 W)) (hM : (↑M : Set (Sym2 W)) ⊆ G.edgeSet)
    (hMatch : (↑M : Set (Sym2 W)).Pairwise (fun e f => ∀ x, x ∈ e → x ∉ f)) :
    #(matchingEndpoints M) = #M * 2 := by
  classical
  unfold matchingEndpoints
  rw [Finset.card_biUnion]
  · exact Finset.sum_const_nat fun e he =>
      Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM he))
  · intro e he f hf hne
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      hMatch he hf hne _ (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hy)

/-- The selected edges whose two endpoints belong to the interior. -/
private noncomputable def matchedInteriorEdges [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (M : Finset (Sym2 (V ⊕ Fin r))) : Finset (Sym2 V) := by
  classical
  exact H.edgeFinset.filter fun e => e.map Sum.inl ∈ M

@[simp]
private theorem mem_matchedInteriorEdges [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {M : Finset (Sym2 (V ⊕ Fin r))} {e : Sym2 V} :
    e ∈ matchedInteriorEdges H M ↔ e ∈ H.edgeSet ∧ e.map Sum.inl ∈ M := by
  classical
  simp [matchedInteriorEdges]

private theorem map_inl_mem_completeJoin {H : SimpleGraph V} {T : SimpleGraph (Fin r)}
    {e : Sym2 V} : e.map Sum.inl ∈ (completeJoin H T).edgeSet ↔ e ∈ H.edgeSet := by
  refine e.inductionOn ?_
  intro a b
  exact completeJoin_adj_inl_inl

private theorem exists_map_inl_of_no_hub {e : Sym2 (V ⊕ Fin r)}
    (h : ¬ ∃ i : Fin r, Sum.inr i ∈ e) : ∃ f : Sym2 V, f.map Sum.inl = e := by
  refine e.inductionOn ?_ h
  rintro (a | i) (b | j) hn
  · exact ⟨s(a, b), rfl⟩
  · exact (hn ⟨j, by simp [Sym2.mem_iff]⟩).elim
  · exact (hn ⟨i, by simp [Sym2.mem_iff]⟩).elim
  · exact (hn ⟨i, by simp [Sym2.mem_iff]⟩).elim

private theorem card_le_card_matchedInteriorEdges_add [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (T : SimpleGraph (Fin r)) (M : Finset (Sym2 (V ⊕ Fin r)))
    (hM : (↑M : Set (Sym2 (V ⊕ Fin r))) ⊆ (completeJoin H T).edgeSet)
    (hMatch : (↑M : Set (Sym2 (V ⊕ Fin r))).Pairwise (fun e f => ∀ x, x ∈ e → x ∉ f)) :
    #M ≤ #(matchedInteriorEdges H M) + r := by
  classical
  let P (e : Sym2 (V ⊕ Fin r)) := ∃ i : Fin r, Sum.inr i ∈ e
  let B := M.filter P
  -- Choose on the subtype, which also allows an empty hub type.
  have hHub : ∀ e ∈ B, ∃ i : Fin r, Sum.inr i ∈ e := fun _ he =>
    (Finset.mem_filter.mp he).2
  choose hub hhub using hHub
  have hpick (e : B) : Sum.inr (hub e.val e.prop) ∈ e.val := hhub _ _
  have hInj : Function.Injective (fun e : B => hub e.val e.prop) := by
    intro e f h
    apply Subtype.ext
    by_contra hne
    have he := (Finset.mem_filter.mp e.prop).1
    have hf := (Finset.mem_filter.mp f.prop).1
    change hub e.val e.prop = hub f.val f.prop at h
    exact hMatch he hf hne _ (hpick e) (by rw [h]; exact hpick f)
  have hB := Fintype.card_le_of_injective _ hInj
  rw [Fintype.card_coe, Fintype.card_fin] at hB
  have hFilter : M.filter (fun e => ¬ P e) =
        (matchedInteriorEdges H M).image (Sym2.map Sum.inl) := by
    ext e
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨he, hno⟩
      obtain ⟨f, rfl⟩ := exists_map_inl_of_no_hub hno
      exact ⟨f, (mem_matchedInteriorEdges H).mpr
        ⟨map_inl_mem_completeJoin.mp (hM he), he⟩, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨((mem_matchedInteriorEdges H).mp hf).2, ?_⟩
      rintro ⟨i, hi⟩
      obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hi
      cases hv
  have hSplit := Finset.card_filter_add_card_filter_not (s := M) P
  rw [hFilter, Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)] at hSplit
  change #B + #(matchedInteriorEdges H M) = #M at hSplit
  omega

/-- Deleting every hub leaves the interior with exactly its selected edges removed. -/
private theorem connected_delete_matchedInteriorEdges [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (T : SimpleGraph (Fin r)) (M : Finset (Sym2 (V ⊕ Fin r)))
    (hDelete : ∀ (D : Finset (V ⊕ Fin r)), #D ≤ r →
      (((completeJoin H T).deleteEdges M).induce {x | x ∉ D}).Connected) :
    (H.deleteEdges (matchedInteriorEdges H M)).Connected := by
  classical
  let hubs := Finset.univ.map (Function.Embedding.inr : Fin r ↪ V ⊕ Fin r)
  let S : Set (V ⊕ Fin r) := {x | x ∉ hubs}
  let G := (completeJoin H T).deleteEdges M
  let K := H.deleteEdges (matchedInteriorEdges H M)
  let lift (v : V) : S := ⟨Sum.inl v, by simp [S, hubs, Finset.mem_map]⟩
  have hBij : Function.Bijective lift := by
    constructor
    · intro v w h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨v | i, hx⟩
      · exact ⟨v, rfl⟩
      · exact (hx (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
  let e : K ≃g G.induce S :=
    { toEquiv := Equiv.ofBijective lift hBij
      map_rel_iff' := by
        intro v w
        change G.Adj (Sum.inl v) (Sum.inl w) ↔ K.Adj v w
        rw [deleteEdges_adj, deleteEdges_adj]
        rw [completeJoin_adj_inl_inl]
        change (H.Adj v w ∧ (s(v, w) : Sym2 V).map Sum.inl ∉ M) ↔
          (H.Adj v w ∧ s(v, w) ∉ matchedInteriorEdges H M)
        rw [mem_matchedInteriorEdges]
        simp only [mem_edgeSet]
        tauto }
  exact e.connected_iff.mpr (hDelete hubs (by simp [hubs]))

private theorem lt_card_neighbors_of_delete_connected {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hW : r + 1 < Fintype.card W)
    (hDelete : ∀ (D : Finset W), #D ≤ r → (G.induce {x | x ∉ D}).Connected)
    (v : W) : r < #(G.neighborFinset v) := by
  classical
  by_contra! hSmall
  let D := G.neighborFinset v
  have hv : v ∉ D := G.notMem_neighborFinset_self v
  have hB : #(insert v D) < Fintype.card W := by
    rw [Finset.card_insert_of_notMem hv]
    exact (Nat.add_le_add_right hSmall 1).trans_lt hW
  obtain ⟨w, hw⟩ := exists_outside hB
  obtain ⟨hwv, hwD⟩ := (not_or.mp (Finset.mem_insert.not.mp hw))
  let S : Set W := {x | x ∉ D}
  let x : S := ⟨v, hv⟩
  let y : S := ⟨w, hwD⟩
  let : Nontrivial S := ⟨x, y, fun h => hwv (congrArg Subtype.val h).symm⟩
  obtain ⟨z, hz⟩ := (hDelete D hSmall).preconnected.exists_adj_of_nontrivial x
  exact z.prop ((G.mem_neighborFinset v z.val).mpr hz)

private theorem degree_two_of_matched [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (T : SimpleGraph (Fin r)) (M : Finset (Sym2 (V ⊕ Fin r)))
    (hM : (↑M : Set (Sym2 (V ⊕ Fin r))) ⊆ (completeJoin H T).edgeSet)
    (hV : r + 4 ≤ Fintype.card V)
    (hDelete : ∀ (D : Finset (V ⊕ Fin r)), #D ≤ r →
      (((completeJoin H T).deleteEdges M).induce {x | x ∉ D}).Connected)
    {v : V} (hv : Sum.inl v ∈ matchingEndpoints M) : 2 ≤ H.degree v := by
  classical
  obtain ⟨e, he, hve⟩ := mem_matchingEndpoints.mp hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  have hw := (mem_edgeSet (G := completeJoin H T)).mp (hM he)
  let G := (completeJoin H T).deleteEdges M
  have hW : r + 1 < Fintype.card (V ⊕ Fin r) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hLarge := lt_card_neighbors_of_delete_connected G hW hDelete (Sum.inl v)
  let A := (H.neighborFinset v).disjSum (Finset.univ : Finset (Fin r))
  have hMem {z : V ⊕ Fin r} : z ∈ A ↔ (completeJoin H T).Adj (Sum.inl v) z := by
    cases z with
    | inl u =>
      rw [completeJoin_adj_inl_inl]
      exact Finset.inl_mem_disjSum.trans (H.mem_neighborFinset v u)
    | inr i => simp [A, completeJoin_adj_inl_inr]
  have hSub : G.neighborFinset (Sum.inl v) ⊆ A.erase w := by
    intro z hz
    obtain ⟨hzAdj, hzDel⟩ := deleteEdges_adj.mp ((G.mem_neighborFinset _ _).mp hz)
    exact Finset.mem_erase.mpr ⟨fun h => hzDel (h.symm ▸ he), hMem.mpr hzAdj⟩
  have hCount := Finset.card_le_card hSub
  have hErase := Finset.card_erase_add_one (hMem.mpr hw)
  have hA : #A = H.degree v + r := by simp [A, card_neighborFinset_eq_degree]
  omega

/-- A removable matching forces the interior edge, endpoint and degree counts. -/
private theorem removable_matching_completeJoin_necessary [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (T : SimpleGraph (Fin r)) (M : Finset (Sym2 (V ⊕ Fin r)))
    (hM : (↑M : Set (Sym2 (V ⊕ Fin r))) ⊆ (completeJoin H T).edgeSet)
    (hCard : #M = r + 2)
    (hMatch : (↑M : Set (Sym2 (V ⊕ Fin r))).Pairwise (fun e f => ∀ x, x ∈ e → x ∉ f))
    (hDelete : ∀ (D : Finset (V ⊕ Fin r)), #D ≤ r →
      (((completeJoin H T).deleteEdges M).induce {x | x ∉ D}).Connected) :
    H.Connected ∧ Fintype.card V + 1 ≤ #H.edgeFinset ∧
      r + 4 ≤ #(degreeTwoVertices H) := by
  classical
  have hEnd := card_matchingEndpoints (completeJoin H T) M hM hMatch
  have hSplit := (matchingEndpoints M).card_toLeft_add_card_toRight
  have hRight : #(matchingEndpoints M).toRight ≤ r := by
    simpa using Finset.card_le_univ (matchingEndpoints M).toRight
  have hLeft : r + 4 ≤ #(matchingEndpoints M).toLeft := by omega
  have hV : r + 4 ≤ Fintype.card V :=
    hLeft.trans (Finset.card_le_univ _)
  have hInterior := card_le_card_matchedInteriorEdges_add H T M hM hMatch
  have hTwo : 2 ≤ #(matchedInteriorEdges H M) := by omega
  let I := matchedInteriorEdges H M
  let K := H.deleteEdges I
  have hK : K.Connected := connected_delete_matchedInteriorEdges H T M hDelete
  have hCount : Fintype.card V ≤ #K.edgeFinset + 1 := by
    simpa only [Nat.card_eq_fintype_card, card_edgeSet] using hK.card_vert_le_card_edgeSet_add_one
  have hEdges : #K.edgeFinset + #I = #H.edgeFinset := by
    dsimp only [K]
    rw [edgeFinset_deleteEdges]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change 2 ≤ #I at hTwo
  have hSize : Fintype.card V + 1 ≤ #H.edgeFinset := by omega
  have hDegSub : (matchingEndpoints M).toLeft ⊆ degreeTwoVertices H := by
    intro v hv
    exact (mem_degreeTwoVertices H v).mpr
      (degree_two_of_matched H T M hM hV hDelete (Finset.mem_toLeft.mp hv))
  exact ⟨hK.mono (deleteEdges_le _), hSize,
    hLeft.trans (Finset.card_le_card hDegSub)⟩

/-- Exact complete-join criterion for a removable matching of size `r + 2`. -/
theorem exists_removable_matching_completeJoin_iff [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (T : SimpleGraph (Fin r)) :
    (∃ M : Finset (Sym2 (V ⊕ Fin r)),
      IsRemovableMatching (completeJoin H T) M (r + 2) r) ↔
      H.Connected ∧ Fintype.card V + 1 ≤ #H.edgeFinset ∧ r + 4 ≤ #(degreeTwoVertices H) := by
  constructor
  · rintro ⟨M, hM, hCard, hMatch, hDelete⟩
    exact removable_matching_completeJoin_necessary H T M hM hCard hMatch hDelete
  · rintro ⟨hH, hSize, hDeg⟩
    exact exists_removable_matching_completeJoin H T hH hSize hDeg

end D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin
