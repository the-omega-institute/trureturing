/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/BridgeLocalization
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Localizes connected sets and cut vertices on the two sides of a bridge. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.BridgeComparison

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization
namespace BridgeSplit

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Each vertex connected to an endpoint of a deleted edge in the original
graph can still reach at least one endpoint after deletion. -/
private theorem reachable_delete_or {x : V} (hr : G.Reachable u x) :
    (G.deleteEdges {s(u, v)}).Reachable u x ∨
      (G.deleteEdges {s(u, v)}).Reachable v x := by
  classical
  have hwalk := (reachable_iff_reflTransGen _ _).mp hr
  clear hr
  induction hwalk with
  | refl => exact Or.inl Reachable.rfl
  | @tail a b _ hab ih =>
    by_cases h : s(a, b) ∈ ({s(u, v)} : Set (Sym2 V))
    · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr Reachable.rfl
      · exact Or.inl Reachable.rfl
    · have e : (G.deleteEdges {s(u, v)}).Adj a b := deleteEdges_adj.mpr ⟨hab, h⟩
      exact ih.imp (·.trans e.reachable) (·.trans e.reachable)

/-- The complementary side of a bridge in a connected graph is precisely
the deleted-edge component of the other endpoint. -/
theorem ofBridge_compl_eq (hG : G.Connected) (he : G.Adj u v)
    (hb : G.IsBridge s(u, v)) :
    (ofBridge he hb).sideᶜ = {x | (G.deleteEdges {s(u, v)}).Reachable v x} := by
  ext x
  change (¬ (G.deleteEdges {s(u, v)}).Reachable u x) ↔ _
  constructor
  · intro hx
    exact (reachable_delete_or (hG u x)).resolve_left hx
  · intro hx hux
    exact isBridge_iff.mp hb (hux.trans hx.symm)

private theorem connected_induce_reachable {D : SimpleGraph V} {x : V} (hDG : D ≤ G) :
    (G.induce {w | D.Reachable x w}).Connected := by
  have hs : (D.connectedComponentMk x).supp = {w | D.Reachable x w} := by
    ext w
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact reachable_comm
  rw [← hs]
  exact (D.connectedComponentMk x).connected_toSimpleGraph.mono (fun _ _ h => hDG h)

/-- Both induced sides of a bridge in a connected graph are connected. -/
theorem ofBridge_connected (hG : G.Connected) (he : G.Adj u v)
    (hb : G.IsBridge s(u, v)) :
    (ofBridge he hb).leftGraph.Connected ∧ (G.induce (ofBridge he hb).sideᶜ).Connected := by
  refine ⟨connected_induce_reachable (deleteEdges_le _), ?_⟩
  rw [ofBridge_compl_eq hG he hb]
  exact connected_induce_reachable (deleteEdges_le _)

variable (p : BridgeSplit G u v)

/-- Every other neighbor of the source belongs to its retained side. -/
theorem mem_side_of_adj_ne {x : V} (hx : G.Adj u x) (hne : x ≠ v) : x ∈ p.side := by
  by_contra hn
  exact hne ((p.cross p.source hn).mp hx).2

/-- Child-side components of distinct bridges from a common source are disjoint. -/
theorem ofBridge_compl_subset_side (hG : G.Connected) {x : V}
    (he : G.Adj u v) (hb : G.IsBridge s(u, v))
    (hx : G.Adj u x) (bx : G.IsBridge s(u, x)) (hne : x ≠ v) :
    (ofBridge hx bx).sideᶜ ⊆ (ofBridge he hb).side := by
  let p := ofBridge he hb
  let q := ofBridge hx bx
  intro w hw
  let f : G.induce q.sideᶜ →g G.deleteEdges {s(u, v)} :=
    ⟨Subtype.val, fun {a b} hab => deleteEdges_adj.mpr ⟨hab, fun h => by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with h | h
      · exact a.property (h.1.symm ▸ q.source)
      · exact b.property (h.2.symm ▸ q.source)⟩⟩
  have hx' : (G.deleteEdges {s(u, v)}).Reachable u x := p.mem_side_of_adj_ne hx hne
  exact hx'.trans (((ofBridge_connected hG hx bx).2 q.dst ⟨w, hw⟩).map f)

/-- A cycle starting on the retained side of a bridge stays entirely there. -/
theorem cycle_support_subset (he : G.Adj u v) (hb : G.IsBridge s(u, v))
    {r : V} {c : G.Walk r r} (hc : c.IsCycle) (hr : r ∈ (ofBridge he hb).side) :
    ∀ w ∈ c.support, w ∈ (ofBridge he hb).side := by
  classical
  intro w hw
  have hreach := (reachable_deleteEdges_iff_exists_walk (v := u) (w := v)
    (v' := r) (w' := w)).mpr
      ⟨c.takeUntil w hw, fun hm =>
        hb.notMem_edges_of_isCycle hc (c.edges_takeUntil_subset_edges hw hm)⟩
  exact hr.trans hreach

/-- The attachment uses a copy of the source as its leaf root. -/
abbrev attachment := D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf (G.induce p.sideᶜ) p.dst

/-- In a unicyclic graph a bridge separating the cycle from its target
has a unicyclic retained side and a tree on the target side. -/
theorem ofBridge_unicyclic_tree [Finite V] (hG : IsUnicyclic G)
    (he : G.Adj u v) (hb : G.IsBridge s(u, v))
    {r : V} {c : G.Walk r r} (hc : c.IsCycle) (hr : r ∈ (ofBridge he hb).side) :
    IsUnicyclic (ofBridge he hb).leftGraph ∧
      (G.induce (ofBridge he hb).sideᶜ).IsTree := by
  classical
  let p := ofBridge he hb
  obtain ⟨hleft, hright⟩ := ofBridge_connected hG.1 he hb
  have hsupport := cycle_support_subset he hb hc hr
  obtain ⟨e, hedge, _⟩ :=
    (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp c.start_mem_support
  induction e using Sym2.ind with
  | h a b =>
    have ha := hsupport a (c.fst_mem_support_of_mem_edges hedge)
    have hb' := hsupport b (c.snd_mem_support_of_mem_edges hedge)
    have hab : G.Adj a b := c.edges_subset_edgeSet hedge
    have hroot {w : Option (p.sideᶜ : Set V)} (hw : p.onePoint.right w ∈ p.side) :
        p.onePoint.right w = u := by
      cases w with
      | none => rfl
      | some w => exact (w.property hw).elim
    let f : p.attachment →g G.deleteEdges {s(a, b)} :=
      ⟨p.onePoint.right, fun {w z} hwz => by
        refine deleteEdges_adj.mpr ⟨?_, ?_⟩
        · have hmap : (p.attachment.map p.onePoint.right).Adj
              (p.onePoint.right w) (p.onePoint.right z) :=
            (map_adj _ _ _ _).mpr ⟨w, z, hwz, rfl, rfl⟩
          exact (congrArg (fun F : SimpleGraph V => F.Adj (p.onePoint.right w)
            (p.onePoint.right z)) p.graph_eq).mp (Or.inr hmap)
        · have eq_root {o : Option (p.sideᶜ : Set V)} {t : V}
              (ht : t ∈ p.side) (heq : p.onePoint.right o = t) : t = u :=
            heq.symm.trans (hroot (heq.symm ▸ ht))
          intro h
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact hab.ne ((eq_root ha h₁).trans (eq_root hb' h₂).symm)
          · exact hab.ne ((eq_root ha h₂).trans (eq_root hb' h₁).symm)⟩
    have hforest : p.attachment.IsAcyclic :=
      (cycle_deletion_tree hG hc hedge).isAcyclic.comap f p.onePoint.right.injective
    have htree : p.attachment.IsTree := ⟨D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf_connected _ _ hright, hforest⟩
    let g : G.induce p.sideᶜ →g p.attachment := ⟨some, id⟩
    have hchild : (G.induce p.sideᶜ).IsTree :=
      ⟨hright, hforest.comap g (Option.some_injective _)⟩
    have hchildCard := (isTree_iff_connected_and_card.mp htree).2
    rw [show Nat.card (Option (p.sideᶜ : Set V)) = Nat.card (p.sideᶜ : Set V) + 1 by
      let := Fintype.ofFinite (p.sideᶜ : Set V)
      simp only [Nat.card_eq_fintype_card, Fintype.card_option]] at hchildCard
    have hedgeCard := p.onePoint.edge_card p.leftGraph p.attachment
    rw [p.graph_eq] at hedgeCard
    have hvertexCard := Set.ncard_add_ncard_compl p.side
    change Nat.card p.side + Nat.card (p.sideᶜ : Set V) = Nat.card V at hvertexCard
    refine ⟨⟨hleft, ?_⟩, hchild⟩
    have hcard := hG.2
    change Nat.card p.leftGraph.edgeSet = Nat.card p.side
    omega

end BridgeSplit
end D5.S3.Combinatorics.Graph.UnicyclicMinimization
