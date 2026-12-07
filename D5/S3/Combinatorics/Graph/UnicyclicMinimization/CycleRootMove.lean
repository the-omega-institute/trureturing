/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/CycleRootMove
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Moves a cut-bearing branch off a cycle vertex and decreases the count. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.NativeForest
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.InteriorLeafMove

open SimpleGraph
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (UniqueCycle)
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic (residual_acyclic residual_roots_eq)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization (cut_of_incident_bridge)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

variable {V : Type*} {G : SimpleGraph V} {a u : V} {c : G.Walk a a}

/-- The vertex set of the attachment at `u`, after deleting the cycle edges. -/
def cycleAttachment (c : G.Walk a a) (u : V) : Set V :=
  ((G.deleteEdges c.edgeSet).connectedComponentMk u).supp

/-- The cycle and the other attachments, retaining `u` as their gluing vertex. -/
def cyclePiece (c : G.Walk a a) (u : V) : Set V :=
  {w | w = u ∨ w ∉ cycleAttachment c u}

namespace CyclePieces

private theorem root_mem_attachment : u ∈ cycleAttachment c u :=
  ConnectedComponent.connectedComponentMk_mem

theorem cycle_vertex_eq (hc : UniqueCycle c) (hu : u ∈ c.support)
    {w : V} (hw : w ∈ c.support) (hA : w ∈ cycleAttachment c u) : w = u :=
  residual_roots_eq hc hu hw
    (((G.deleteEdges c.edgeSet).connectedComponentMk u).reachable_of_mem_supp
      root_mem_attachment hA) |>.symm

private theorem support_mem_piece (hc : UniqueCycle c) (hu : u ∈ c.support)
    {w : V} (hw : w ∈ c.support) : w ∈ cyclePiece c u := by
  change w = u ∨ w ∉ cycleAttachment c u
  by_cases h : w ∈ cycleAttachment c u
  · exact Or.inl (cycle_vertex_eq hc hu hw h)
  · exact Or.inr h

/-- Identify the two copies of the original cycle root on the original vertex type. -/
def gluing (c : G.Walk a a) (u : V) : OnePoint (cycleAttachment c u) (cyclePiece c u) V where
  left := Function.Embedding.subtype _
  right := Function.Embedding.subtype _
  a := ⟨u, root_mem_attachment⟩
  b := ⟨u, Or.inl rfl⟩
  identify x y := by
    constructor
    · intro h
      have he : x.val = y.val := h
      have hy : y.val = u := y.property.resolve_right (fun hn => hn (he ▸ x.property))
      exact ⟨Subtype.ext (he.trans hy), Subtype.ext hy⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  cover w := by
    by_cases hw : w ∈ cycleAttachment c u
    · exact Or.inl ⟨⟨w, hw⟩, rfl⟩
    · exact Or.inr ⟨⟨w, Or.inr hw⟩, rfl⟩

/-- The retained tree has every original edge whose endpoints lie in the attachment. -/
abbrev treeGraph (c : G.Walk a a) (u : V) : SimpleGraph (cycleAttachment c u) :=
  G.induce (cycleAttachment c u)

/-- The moving piece has every original edge whose endpoints lie in its vertex set. -/
abbrev pieceGraph (c : G.Walk a a) (u : V) : SimpleGraph (cyclePiece c u) :=
  G.induce (cyclePiece c u)

theorem isTree (hc : UniqueCycle c) (hu : u ∈ c.support) : (treeGraph c u).IsTree := by
  have h : treeGraph c u = (G.deleteEdges c.edgeSet).induce (cycleAttachment c u) := by
    ext x y
    change G.Adj x.val y.val ↔ (G.deleteEdges c.edgeSet).Adj x.val y.val
    rw [deleteEdges_adj]
    refine ⟨fun hxy => ⟨hxy, ?_⟩, And.left⟩
    intro he
    have hx := cycle_vertex_eq hc hu (c.fst_mem_support_of_mem_edges he) x.property
    have hy := cycle_vertex_eq hc hu (c.snd_mem_support_of_mem_edges he) y.property
    exact hxy.ne (hx.trans hy.symm)
  rw [h]
  exact (residual_acyclic hc).isTree_connectedComponent _

theorem graph_eq (hc : UniqueCycle c) (hu : u ∈ c.support) :
    (gluing c u).graph (treeGraph c u) (pieceGraph c u) = G := by
  ext x y
  change ((treeGraph c u).map (gluing c u).left).Adj x y ∨
    ((pieceGraph c u).map (gluing c u).right).Adj x y ↔ G.Adj x y
  rw [map_adj, map_adj]
  constructor
  · rintro (⟨v, w, h, rfl, rfl⟩ | ⟨v, w, h, rfl, rfl⟩)
    · exact h
    · exact h
  · intro h
    by_cases he : s(x, y) ∈ c.edgeSet
    · exact Or.inr ⟨⟨x, support_mem_piece hc hu (c.fst_mem_support_of_mem_edges he)⟩,
        ⟨y, support_mem_piece hc hu (c.snd_mem_support_of_mem_edges he)⟩, h, rfl, rfl⟩
    · have hxy : (G.deleteEdges c.edgeSet).Adj x y := deleteEdges_adj.mpr ⟨h, he⟩
      have hm : x ∈ cycleAttachment c u ↔ y ∈ cycleAttachment c u :=
        ((G.deleteEdges c.edgeSet).connectedComponentMk u).mem_supp_congr_adj hxy
      by_cases hx : x ∈ cycleAttachment c u
      · exact Or.inl ⟨⟨x, hx⟩, ⟨y, hm.mp hx⟩, h, rfl, rfl⟩
      · exact Or.inr ⟨⟨x, Or.inr hx⟩, ⟨y, Or.inr (hx ∘ hm.mpr)⟩, h, rfl, rfl⟩

theorem piece_isUnicyclic [Finite V] (hG : IsUnicyclic G)
    (hc : UniqueCycle c) (hu : u ∈ c.support) : IsUnicyclic (pieceGraph c u) := by
  classical
  have hconn : (pieceGraph c u).Connected := by
    have hall : (((gluing c u).graph (treeGraph c u) (pieceGraph c u)).induce Set.univ).Connected := by
      rw [graph_eq hc hu]
      exact G.induceUnivIso.connected_iff.mpr hG.1
    have h := (gluing c u).connected_right (treeGraph c u) (pieceGraph c u) hall
      ⟨(gluing c u).b, Set.mem_univ _⟩
    exact (pieceGraph c u).induceUnivIso.connected_iff.mp (by simpa using h)
  refine ⟨hconn, ?_⟩
  have hunion : cycleAttachment c u ∪ cyclePiece c u = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hw : w ∈ cycleAttachment c u
    · exact Or.inl hw
    · exact Or.inr (Or.inr hw)
  have hinter : cycleAttachment c u ∩ cyclePiece c u = {u} := by
    ext w
    change (w ∈ cycleAttachment c u ∧ (w = u ∨ w ∉ cycleAttachment c u)) ↔ w = u
    exact ⟨fun ⟨h, e⟩ => e.resolve_right (fun hn => hn h),
      fun e => ⟨e.symm ▸ root_mem_attachment, Or.inl e⟩⟩
  have hv := Set.ncard_union_add_ncard_inter (cycleAttachment c u) (cyclePiece c u)
  rw [hunion, hinter, Set.ncard_univ, Set.ncard_singleton] at hv
  have he := (gluing c u).edge_card (treeGraph c u) (pieceGraph c u)
  rw [graph_eq hc hu, hG.2] at he
  have ht := (isTree_iff_connected_and_card.mp (isTree hc hu)).2
  change Nat.card V + 1 = Nat.card (cycleAttachment c u) + Nat.card (cyclePiece c u) at hv
  omega

private theorem piece_root_adj_iff {w : cyclePiece c u} :
    G.Adj u w.val ↔ s(u, w.val) ∈ c.edgeSet := by
  refine ⟨fun h => ?_, c.adj_of_mem_edges⟩
  by_contra he
  have hr : (G.deleteEdges c.edgeSet).Adj u w.val := deleteEdges_adj.mpr ⟨h, he⟩
  have hw : w.val ∈ cycleAttachment c u :=
    ((G.deleteEdges c.edgeSet).connectedComponentMk u).mem_supp_of_adj_mem_supp
      root_mem_attachment hr
  exact h.ne (w.property.resolve_right (fun hn => hn hw)).symm

end CyclePieces

/-- Replace each edge from the old root to a cycle neighbor by the edge
from the new root to that same neighbor. Other edges are retained. -/
def cycleRootRelocation (c : G.Walk a a) (u v : V) : SimpleGraph V :=
  G.deleteEdges {e | e ∈ c.edgeSet ∧ u ∈ e} ⊔
    fromEdgeSet {e | ∃ w, s(u, w) ∈ c.edgeSet ∧ e = s(v, w)}

namespace CyclePieces

/-- The gluing move implements the explicit cycle edge replacement. -/
theorem move_graph_eq (hc : UniqueCycle c) (hu : u ∈ c.support)
    (v : cycleAttachment c u) :
    ((gluing c u).move v).graph (treeGraph c u) (pieceGraph c u) =
      cycleRootRelocation c u v.val := by
  classical
  let p := gluing c u
  let H := treeGraph c u
  let K := pieceGraph c u
  have hroot : (p.move v).right p.b = v.val := ((p.move v).root_eq).symm
  have hother {w : cyclePiece c u} (hw : w.val ≠ u) : (p.move v).right w = w.val :=
    p.move_right_of_ne v (fun h => hw (congrArg Subtype.val h))
  have outside {w : V} (he : s(u, w) ∈ c.edgeSet) : w ∉ cycleAttachment c u := by
    intro hm
    exact (c.adj_of_mem_edges he).ne
      (cycle_vertex_eq hc hu (c.snd_mem_support_of_mem_edges he) hm).symm
  have left_survives {x y : cycleAttachment c u} (h : H.Adj x y) :
      (G.deleteEdges {e | e ∈ c.edgeSet ∧ u ∈ e}).Adj x.val y.val := by
    refine deleteEdges_adj.mpr ⟨h, fun he => ?_⟩
    exact (show G.Adj x.val y.val from h).ne
      ((cycle_vertex_eq hc hu (c.fst_mem_support_of_mem_edges he.1) x.property).trans
        (cycle_vertex_eq hc hu (c.snd_mem_support_of_mem_edges he.1) y.property).symm)
  have replacement {w : cyclePiece c u} (h : K.Adj p.b w) :
      (fromEdgeSet {e | ∃ z, s(u, z) ∈ c.edgeSet ∧ e = s(v.val, z)}).Adj v.val w.val := by
    have he := piece_root_adj_iff.mp h
    exact (fromEdgeSet_adj _).mpr ⟨⟨w.val, he, rfl⟩, fun h => outside he (h ▸ v.property)⟩
  ext x y
  change (H.map (p.move v).left).Adj x y ∨ (K.map (p.move v).right).Adj x y ↔
    (G.deleteEdges {e | e ∈ c.edgeSet ∧ u ∈ e}).Adj x y ∨
      (fromEdgeSet {e | ∃ w, s(u, w) ∈ c.edgeSet ∧ e = s(v.val, w)}).Adj x y
  rw [map_adj, map_adj]
  constructor
  · rintro (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · exact Or.inl (left_survives h)
    · by_cases hi : i.val = u
      · have hi' : i = p.b := Subtype.ext hi
        subst i
        have hj : j.val ≠ u := fun hj => h.ne (Subtype.ext hj.symm)
        rw [hroot, hother hj]
        exact Or.inr (replacement h)
      · by_cases hj : j.val = u
        · have hj' : j = p.b := Subtype.ext hj
          subst j
          rw [hother hi, hroot]
          exact Or.inr (replacement h.symm).symm
        · rw [hother hi, hother hj]
          exact Or.inl (deleteEdges_adj.mpr ⟨h, fun he => by
            have hm : u = i.val ∨ u = j.val := by simpa using he.2
            exact hm.elim (fun e => hi e.symm) (fun e => hj e.symm)⟩)
  · rintro (hf | hf)
    · obtain ⟨hg, hn⟩ := deleteEdges_adj.mp hf
      have h := (graph_eq hc hu).symm ▸ hg
      change (H.map p.left).Adj x y ∨ (K.map p.right).Adj x y at h
      rw [map_adj, map_adj] at h
      rcases h with ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩
      · exact Or.inl ⟨i, j, h, rfl, rfl⟩
      · have hi : i.val ≠ u := by
          intro hi
          change s(i.val, j.val) ∉ {e | e ∈ c.edgeSet ∧ u ∈ e} at hn
          change G.Adj i.val j.val at h
          rw [hi] at hn h
          exact hn ⟨piece_root_adj_iff.mp h, by simp⟩
        have hj : j.val ≠ u := by
          intro hj
          change s(i.val, j.val) ∉ {e | e ∈ c.edgeSet ∧ u ∈ e} at hn
          change G.Adj i.val j.val at h
          rw [hj, Sym2.eq_swap] at hn
          rw [hj] at h
          exact hn ⟨piece_root_adj_iff.mp h.symm, by simp⟩
        exact Or.inr ⟨i, j, h, hother hi, hother hj⟩
    · obtain ⟨⟨w, he, h⟩, _⟩ := (fromEdgeSet_adj _).mp hf
      let j : cyclePiece c u := ⟨w, Or.inr (outside he)⟩
      have hj : w ≠ u := (c.adj_of_mem_edges he).ne.symm
      have hedge : K.Adj p.b j := c.adj_of_mem_edges he
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨p.b, j, hedge, hroot, hother hj⟩
      · exact Or.inr ⟨j, p.b, hedge.symm, hother hj, hroot⟩

end CyclePieces

open CyclePieces (gluing treeGraph pieceGraph)

/-- An interior cycle root with two cut neighbors along its native attachment
edges can move to one of them. Both roots are cut in the retained tree. The
move preserves every cut status and strictly decreases the connected-set count. -/
theorem move_interior_cycle_root [Finite V] (hG : IsUnicyclic G)
    (hc : UniqueCycle c) (hu : u ∈ c.support) {x y : V}
    (hxy : x ≠ y) (hxu : (G.deleteEdges c.edgeSet).Adj x u)
    (huy : (G.deleteEdges c.edgeSet).Adj u y)
    (hxcut : ¬ (G.induce ({x}ᶜ : Set V)).Connected)
    (hycut : ¬ (G.induce ({y}ᶜ : Set V)).Connected) :
    ∃ v : cycleAttachment c u, (v.val = x ∨ v.val = y) ∧
      (¬ ((treeGraph c u).induce ({(gluing c u).a}ᶜ : Set (cycleAttachment c u))).Connected) ∧
      (¬ ((treeGraph c u).induce ({v}ᶜ : Set (cycleAttachment c u))).Connected) ∧
      let G' := cycleRootRelocation c u v.val
      IsUnicyclic G' ∧
      (∀ w : V, (¬ (G.induce ({w}ᶜ : Set V)).Connected) ↔
        (¬ (G'.induce ({w}ᶜ : Set V)).Connected)) ∧
      cutCount G' = cutCount G ∧ connectedSetCount G' < connectedSetCount G := by
  classical
  let p := gluing c u
  let H := treeGraph c u
  let K := pieceGraph c u
  let C := (G.deleteEdges c.edgeSet).connectedComponentMk u
  have rootMem : u ∈ C.supp := p.a.property
  let X : cycleAttachment c u := ⟨x, C.mem_supp_of_adj_mem_supp rootMem hxu.symm⟩
  let Y : cycleAttachment c u := ⟨y, C.mem_supp_of_adj_mem_supp rootMem huy⟩
  have hXU : H.Adj X p.a := (deleteEdges_adj.mp hxu).1
  have hUY : H.Adj p.a Y := (deleteEdges_adj.mp huy).1
  have hXY : X ≠ Y := fun h => hxy (congrArg Subtype.val h)
  have hH := CyclePieces.isTree hc hu
  have hK := CyclePieces.piece_isUnicyclic hG hc hu
  have hbX := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hXU
  have hbY := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hUY
  have : Nontrivial (cycleAttachment c u) := ⟨⟨X, p.a, hXU.ne⟩⟩
  have : Nontrivial (cyclePiece c u) := by
    let q := c.rotate u hu
    have hq := hc.1.rotate hu
    have hmem : q.snd ∈ c.support := (c.mem_support_rotate_iff u hu).mp (q.getVert_mem_support 1)
    have hne := (q.adj_snd hq.not_nil).ne
    exact ⟨⟨p.b, ⟨q.snd, CyclePieces.support_mem_piece hc hu hmem⟩,
      fun e => hne (congrArg Subtype.val e)⟩⟩
  have hUcut : ¬ (H.induce ({p.a}ᶜ : Set (cycleAttachment c u))).Connected :=
    cut_of_incident_bridge hXY hXU hUY hbX
  have retained_cut {w : cycleAttachment c u} (hne : w ≠ p.a)
      (hcut : ¬ (G.induce ({w.val}ᶜ : Set V)).Connected) :
      ¬ (H.induce ({w}ᶜ : Set (cycleAttachment c u))).Connected := by
    have h := p.connected_delete_left_iff H K hK.1 hne
    change (((gluing c u).graph H K).induce ({w.val}ᶜ : Set V)).Connected ↔ _ at h
    rw [CyclePieces.graph_eq hc hu] at h
    exact (not_congr h).mp hcut
  obtain ⟨w, hw, hcut, hlt⟩ :
      ∃ w : cycleAttachment c u, (w.val = x ∨ w.val = y) ∧
        (¬ (H.induce ({w}ᶜ : Set (cycleAttachment c u))).Connected) ∧
        rootedCount H w < rootedCount H p.a := by
    rcases rootedCount_lt_of_incident_bridges hXY hXU hUY hbX hbY with hx | hy
    · exact ⟨X, Or.inl rfl, retained_cut hXU.ne hxcut, hx⟩
    · exact ⟨Y, Or.inr rfl, retained_cut hUY.ne.symm hycut, hy⟩
  have original : p.graph H K = G := CyclePieces.graph_eq hc hu
  have moved : (p.move w).graph H K = cycleRootRelocation c u w.val :=
    CyclePieces.move_graph_eq hc hu w
  have hU := p.unicyclic_reattach H K hH.connected hK.1 w (original.symm ▸ hG)
  have hcuts := p.cut_reattach H K hH.connected hK.1 w hUcut hcut
  have hcnt := p.cutCount_reattach H K hH.connected hK.1 w hUcut hcut
  have hcount := p.connectedSetCount_move_lt H K hK.1 hlt
  rw [moved] at hU
  rw [original, moved] at hcuts hcnt hcount
  exact ⟨w, hw, hUcut, hcut, hU, hcuts, hcnt.symm, hcount⟩

end D5.S3.Combinatorics.Graph.UnicyclicMinimization
