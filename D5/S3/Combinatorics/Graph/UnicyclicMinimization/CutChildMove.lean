/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/CutChildMove
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rehangs a cut-bearing branch without changing the order or cut count. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.BridgeLocalization
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.InteriorLeafMove

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization
namespace BridgeSplit

variable {V : Type*} {G : SimpleGraph V} {u v : V} (p : BridgeSplit G u v)

/-- A vertex incident to a bridge and a distinct second edge is cut.
The two nontrivial glued pieces witness the disconnection. -/
private theorem cut_of_bridge_and_adj {G : SimpleGraph V}
    {u x y : V} (hxy : x ≠ y) (hux : G.Adj u x) (huy : G.Adj u y)
    (bx : G.IsBridge s(u, x)) :
    ¬ (G.induce ({u}ᶜ : Set V)).Connected := by
  let q := ofBridge hux bx
  have hy : y ∈ q.side := q.mem_side_of_adj_ne huy hxy.symm
  have : Nontrivial q.side := ⟨⟨q.src, ⟨y, hy⟩, fun h => huy.ne (congrArg Subtype.val h)⟩⟩
  have : Nontrivial (Option (q.sideᶜ : Set V)) := ⟨⟨none, some q.dst, by simp⟩⟩
  have h := q.onePoint.not_connected_delete_root q.leftGraph q.attachment
  change ¬ ((q.onePoint.graph q.leftGraph q.attachment).induce ({u}ᶜ : Set V)).Connected at h
  rwa [q.graph_eq] at h

/-- Moving the bridge's target component to a cut neighbor along one of two
retained incident bridges strictly lowers the count. -/
private theorem move_to_retained_cut_neighbor [Finite V] (hG : IsUnicyclic G)
    {x y : V} (hleft : p.leftGraph.Connected) (hright : (G.induce p.sideᶜ).Connected)
    (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hux : G.Adj u x) (huy : G.Adj u y) (bx : G.IsBridge s(u, x)) (by' : G.IsBridge s(u, y))
    (hxcut : ¬ (G.induce ({x}ᶜ : Set V)).Connected)
    (hycut : ¬ (G.induce ({y}ᶜ : Set V)).Connected) :
    ∃ w : V, (w = x ∨ w = y) ∧
      let G' := G.deleteEdges {s(u, v)} ⊔ edge w v
      IsUnicyclic G' ∧
      (∀ z : V, (¬ (G.induce ({z}ᶜ : Set V)).Connected) ↔
        (¬ (G'.induce ({z}ᶜ : Set V)).Connected)) ∧
      cutCount G' = cutCount G ∧ connectedSetCount G' < connectedSetCount G := by
  let H := p.leftGraph
  let K := p.attachment
  let X : p.side := ⟨x, p.mem_side_of_adj_ne hux hxv⟩
  let Y : p.side := ⟨y, p.mem_side_of_adj_ne huy hyv⟩
  have hUX : H.Adj p.src X := hux
  have hUY : H.Adj p.src Y := huy
  have hbX : H.IsBridge s(p.src, X) := bridge_induce bx
  have hbY : H.IsBridge s(p.src, Y) := bridge_induce by'
  have hXY : X ≠ Y := fun h => hxy (congrArg Subtype.val h)
  have hK : K.Connected := D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf_connected _ _ hright
  have : Nontrivial p.side := ⟨⟨p.src, X, hUX.ne⟩⟩
  have : Nontrivial (Option (p.sideᶜ : Set V)) := ⟨⟨none, some p.dst, by simp⟩⟩
  have hUcut := cut_of_bridge_and_adj hXY hUX hUY hbX
  have base_cut {w : p.side} (hne : w ≠ p.src)
      (hc : ¬ (G.induce ({w.val}ᶜ : Set V)).Connected) :
      ¬ (H.induce ({w}ᶜ : Set p.side)).Connected := by
    have h := p.onePoint.connected_delete_left_iff H K hK hne
    change ((p.onePoint.graph H K).induce ({w.val}ᶜ : Set V)).Connected ↔ _ at h
    rw [p.graph_eq] at h
    exact (not_congr h).mp hc
  have finish (w : p.side) (hw : w.val = x ∨ w.val = y)
      (hc : ¬ (H.induce ({w}ᶜ : Set p.side)).Connected)
      (hlt : rootedCount H w < rootedCount H p.src) :
      ∃ w : V, (w = x ∨ w = y) ∧
        let G' := G.deleteEdges {s(u, v)} ⊔ edge w v
        IsUnicyclic G' ∧
        (∀ z : V, (¬ (G.induce ({z}ᶜ : Set V)).Connected) ↔
          (¬ (G'.induce ({z}ᶜ : Set V)).Connected)) ∧
        cutCount G' = cutCount G ∧ connectedSetCount G' < connectedSetCount G := by
    have hu := p.onePoint.unicyclic_reattach H K hleft hK w (p.graph_eq.symm ▸ hG)
    have hcut := p.onePoint.cut_reattach H K hleft hK w hUcut hc
    have hcnt := p.onePoint.cutCount_reattach H K hleft hK w hUcut hc
    have hlt' := p.onePoint.connectedSetCount_move_lt H K hK hlt
    rw [p.move_graph_eq] at hu
    rw [p.graph_eq, p.move_graph_eq] at hcut hcnt hlt'
    exact ⟨w.val, hw, hu, hcut, hcnt.symm, hlt'⟩
  have hbX' : H.IsBridge s(X, p.src) := Sym2.eq_swap ▸ hbX
  rcases rootedCount_lt_of_incident_bridges hXY hUX.symm hUY hbX' hbY with h | h
  · exact finish X (Or.inl rfl) (base_cut hUX.ne.symm hxcut) h
  · exact finish Y (Or.inr rfl) (base_cut hUY.ne.symm hycut) h

end BridgeSplit

/-- Audited move 1. Among any three distinct cut neighbors across bridges,
choose a child whose deletion side misses the cycle and move that entire side
to another cut neighbor. The old and new graphs have the same vertex type. -/
theorem move_cut_child {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsUnicyclic G)
    {u : V} (neighbor : Fin 3 → V) (hinj : Function.Injective neighbor)
    (h : ∀ i, G.Adj u (neighbor i) ∧ G.IsBridge s(u, neighbor i) ∧
      ¬ (G.induce ({neighbor i}ᶜ : Set V)).Connected) :
    ∃ i j : Fin 3, i ≠ j ∧
      let p := BridgeSplit.ofBridge (h i).1 (h i).2.1
      let G' := G.deleteEdges {s(u, neighbor i)} ⊔ edge (neighbor j) (neighbor i)
      IsUnicyclic p.leftGraph ∧ (G.induce p.sideᶜ).IsTree ∧
      Nontrivial (p.sideᶜ : Set V) ∧
      (∀ k, k ≠ i → neighbor k ∈ p.side) ∧
      (∀ (r : V) (c : G.Walk r r), c.IsCycle → ∀ w ∈ c.support, w ∈ p.side) ∧
      ¬ G.Adj (neighbor j) (neighbor i) ∧ IsUnicyclic G' ∧
      (∀ w : V, (¬ (G.induce ({w}ᶜ : Set V)).Connected) ↔
        (¬ (G'.induce ({w}ᶜ : Set V)).Connected)) ∧
      cutCount G' = cutCount G ∧ connectedSetCount G' < connectedSetCount G := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨r, c, hcycle, hunique⟩ := exists_uniqueCycle_of_isUnicyclic hG
  let split (i : Fin 3) := BridgeSplit.ofBridge (h i).1 (h i).2.1
  have hselect : ∃ i, r ∈ (split i).side := by
    by_cases hr : r ∈ (split 0).side
    · exact ⟨0, hr⟩
    · exact ⟨1, BridgeSplit.ofBridge_compl_subset_side hG.1 (h 1).1 (h 1).2.1
        (h 0).1 (h 0).2.1 (fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he)) hr⟩
  obtain ⟨i, hi⟩ := hselect
  let p := split i
  obtain ⟨hleft, hright⟩ := BridgeSplit.ofBridge_unicyclic_tree hG (h i).1 (h i).2.1 hcycle hi
  have hother (k : Fin 3) (hk : k ≠ i) : neighbor k ∈ p.side :=
    p.mem_side_of_adj_ne (h k).1 (fun he => hk (hinj he))
  have hcycles (r' : V) (c' : G.Walk r' r') (hc' : c'.IsCycle) (w : V) (hw : w ∈ c'.support) :
      w ∈ p.side := by
    obtain ⟨e, he, hwe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc'.not_nil).mp hw
    have he' : e ∈ c'.edgeSet := he
    rw [hunique r' c' hc'] at he'
    exact BridgeSplit.cycle_support_subset (h i).1 (h i).2.1 hcycle hi w
      (Walk.mem_support_of_mem_edges he' hwe)
  have hchild : Nontrivial (p.sideᶜ : Set V) := by
    have hex : ∃ w, G.Adj (neighbor i) w ∧ w ≠ u := by
      by_contra! hn
      exact (h i).2.2 (hG.1.induce_compl_singleton_of_degree_eq_one
        (degree_eq_one_iff_existsUnique_adj.mpr ⟨u, (h i).1.symm, hn⟩))
    obtain ⟨w, hw, hwu⟩ := hex
    have hside : w ∉ p.side := fun hw' => hwu ((p.cross hw' p.target).mp hw.symm).1
    exact ⟨⟨⟨w, hside⟩, p.dst, fun he => hw.ne (congrArg Subtype.val he).symm⟩⟩
  let a := i + 1
  let b := i + 2
  have hai : a ≠ i := by fin_cases i <;> decide
  have hbi : b ≠ i := by fin_cases i <;> decide
  have hab : a ≠ b := by fin_cases i <;> decide
  obtain ⟨w, hw, hmove⟩ := p.move_to_retained_cut_neighbor hG hleft.1 hright.connected
    (fun e => hab (hinj e)) (fun e => hai (hinj e)) (fun e => hbi (hinj e))
    (h a).1 (h b).1 (h a).2.1 (h b).2.1 (h a).2.2 (h b).2.2
  have hfresh (j : Fin 3) (hj : j ≠ i) : ¬ G.Adj (neighbor j) (neighbor i) := by
    intro hadj
    exact (h j).1.ne ((p.cross (hother j hj) p.target).mp hadj).1.symm
  rcases hw with rfl | rfl
  · exact ⟨i, a, hai.symm, hleft, hright, hchild, hother, hcycles, hfresh a hai, hmove⟩
  · exact ⟨i, b, hbi.symm, hleft, hright, hchild, hother, hcycles, hfresh b hbi, hmove⟩

end D5.S3.Combinatorics.Graph.UnicyclicMinimization
