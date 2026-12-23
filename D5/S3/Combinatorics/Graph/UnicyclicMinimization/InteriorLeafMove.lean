/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/InteriorLeafMove
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rehangs a leaf to decrease the connected-set count while preserving the cut count. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.BridgeComparison

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

namespace BridgeSplit

variable {V : Type*} {G : SimpleGraph V} {u l : V} (p : BridgeSplit G u l)

/-- For a single bridge the gluing move deletes that edge and inserts the
edge from the new source to the existing target, with fixed vertex labels. -/
theorem move_graph_eq (a : p.side) :
    (p.onePoint.move a).graph p.leftGraph (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf (G.induce p.sideᶜ) p.dst) =
      G.deleteEdges {s(u, l)} ⊔ edge a.val l := by
  have right_none : (p.onePoint.move a).right none = a.val :=
    (p.onePoint.move a).root_eq.symm
  have right_some (y : (p.sideᶜ : Set V)) :
      (p.onePoint.move a).right (some y) = y.val :=
    p.onePoint.move_right_of_ne _ (by simp [BridgeSplit.onePoint])
  have cross_ne (x : p.side) (y : (p.sideᶜ : Set V)) : x.val ≠ y.val :=
    fun h => y.property (h ▸ x.property)
  ext x y
  rw [OnePoint.graph, sup_adj, map_adj, map_adj, sup_adj, edge_adj, deleteEdges_adj]
  constructor
  · rintro (⟨v, w, hadj, rfl, rfl⟩ | ⟨v, w, hadj, hv, hw⟩)
    · left
      refine ⟨hadj, fun h => ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with h | h
      · exact p.target ((congrArg (· ∈ p.side) h.2).mp w.property)
      · exact p.target ((congrArg (· ∈ p.side) h.1).mp v.property)
    · cases v <;> cases w
      case none.none => exact False.elim hadj
      case none.some w =>
        change w = p.dst at hadj
        subst w
        rw [right_none] at hv
        rw [right_some] at hw
        subst x y
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, cross_ne a p.dst⟩
      case some.none v =>
        change v = p.dst at hadj
        subst v
        rw [right_some] at hv
        rw [right_none] at hw
        subst x y
        exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, (cross_ne a p.dst).symm⟩
      case some.some v w =>
        rw [right_some] at hv hw
        subst x y
        left
        refine ⟨hadj, fun h => ?_⟩
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with h | h
        · exact v.property (h.1.symm ▸ p.source)
        · exact w.property (h.2.symm ▸ p.source)
  · rintro (⟨hadj, hne⟩ | ⟨h | h, _⟩)
    · by_cases hx : x ∈ p.side <;> by_cases hy : y ∈ p.side
      · exact Or.inl ⟨⟨x, hx⟩, ⟨y, hy⟩, hadj, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := (p.cross hx hy).mp hadj
        exact (hne rfl).elim
      · obtain ⟨rfl, rfl⟩ := (p.cross hy hx).mp hadj.symm
        exact (hne (Set.mem_singleton_iff.mpr Sym2.eq_swap)).elim
      · exact Or.inr ⟨some ⟨x, hx⟩, some ⟨y, hy⟩, hadj, right_some _, right_some _⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨none, some p.dst, rfl, right_none, right_some _⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨some p.dst, none, rfl, right_some _, right_none⟩

end BridgeSplit

/-- A bridge and a second incident edge certify that the shared vertex is cut. -/
theorem cut_of_incident_bridge {V : Type*} {G : SimpleGraph V} {x u y : V}
    (hxy : x ≠ y) (hxu : G.Adj x u) (huy : G.Adj u y)
    (bx : G.IsBridge s(x, u)) :
    ¬ (G.induce ({u}ᶜ : Set V)).Connected := by
  intro h
  let D := G.deleteEdges {s(x, u)}
  let f : G.induce ({u}ᶜ : Set V) →g D :=
    ⟨Subtype.val, fun {v w} e => deleteEdges_adj.mpr ⟨e, fun he => by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with he | he
      · exact w.property he.2
      · exact v.property he.1⟩⟩
  have hreach : D.Reachable x y :=
    (h ⟨x, hxu.ne⟩ ⟨y, huy.ne.symm⟩).map f
  have hey : D.Adj y u := deleteEdges_adj.mpr ⟨huy.symm, fun he => by
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with he | he
    · exact hxy he.1.symm
    · exact hxu.ne he.2.symm⟩
  exact isBridge_iff.mp bx (hreach.trans hey.reachable)

/-- Audited move 2. A pendant leaf at a vertex with two cut neighbors across
distinct bridges can be moved to one of those neighbors. The move strictly
decreases the number of nonempty connected induced sets and preserves the
unicyclic condition and every vertex's cut status. -/
theorem move_interior_leaf {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsUnicyclic G)
    {l u x y : V} (hlu : G.Adj l u) (hleaf : ∀ w, G.Adj l w → w = u)
    (hxy : x ≠ y) (hxu : G.Adj x u) (huy : G.Adj u y)
    (bx : G.IsBridge s(x, u)) (by' : G.IsBridge s(u, y))
    (hxcut : ¬ (G.induce ({x}ᶜ : Set V)).Connected)
    (hycut : ¬ (G.induce ({y}ᶜ : Set V)).Connected) :
    ∃ v : V, (v = x ∨ v = y) ∧
      let G' := G.deleteEdges {s(u, l)} ⊔ edge v l
      IsUnicyclic G' ∧
      (∀ w : V, (¬ (G.induce ({w}ᶜ : Set V)).Connected) ↔
        (¬ (G'.induce ({w}ᶜ : Set V)).Connected)) ∧
      cutCount G' = cutCount G ∧ connectedSetCount G' < connectedSetCount G := by
  classical
  let := Fintype.ofFinite V
  let p : BridgeSplit G u l :=
    { side := {l}ᶜ
      source := hlu.ne.symm
      target := fun h => h rfl
      cross := by
        intro a b _ hb
        have he : b = l := not_not.mp hb
        subst b
        exact ⟨fun h => ⟨hleaf a h.symm, rfl⟩, fun ⟨rfl, _⟩ => hlu.symm⟩ }
  let H := p.leftGraph
  let K := D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf (G.induce p.sideᶜ) p.dst
  have hH : H.Connected := by
    apply hG.1.induce_compl_singleton_of_degree_eq_one
    exact degree_eq_one_iff_existsUnique_adj.mpr ⟨u, hlu, hleaf⟩
  have hxl : x ≠ l := fun he => hxcut (he.symm ▸ hH)
  have hyl : y ≠ l := fun he => hycut (he.symm ▸ hH)
  let X : p.side := ⟨x, hxl⟩
  let Y : p.side := ⟨y, hyl⟩
  have hXU : H.Adj X p.src := hxu
  have hUY : H.Adj p.src Y := huy
  have hbX : H.IsBridge s(X, p.src) := bridge_induce bx
  have hbY : H.IsBridge s(p.src, Y) := bridge_induce by'
  have hXY : X ≠ Y := fun h => hxy (congrArg Subtype.val h)
  have hK : K.Connected := by
    apply D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.addLeaf_connected
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨p.dst, fun w => ?_⟩
    have hw : w.val = l := not_not.mp w.property
    have he : w = p.dst := Subtype.ext hw
    rw [he]
  have : Nontrivial p.side := ⟨⟨X, p.src, hXU.ne⟩⟩
  have : Nontrivial (Option (p.sideᶜ : Set V)) := ⟨⟨none, some p.dst, by simp⟩⟩
  have hUcut : ¬ (H.induce ({p.src}ᶜ : Set p.side)).Connected :=
    cut_of_incident_bridge hXY hXU hUY hbX
  have base_cut {w : p.side} (hne : w ≠ p.src)
      (hc : ¬ (G.induce ({w.val}ᶜ : Set V)).Connected) :
      ¬ (H.induce ({w}ᶜ : Set p.side)).Connected := by
    have he := p.onePoint.connected_delete_left_iff H K hK hne
    change ((p.onePoint.graph H K).induce ({w.val}ᶜ : Set V)).Connected ↔ _ at he
    rw [p.graph_eq] at he
    exact (not_congr he).mp hc
  have finish (w : p.side) (hw : w.val = x ∨ w.val = y)
      (hc : ¬ (H.induce ({w}ᶜ : Set p.side)).Connected)
      (hlt : rootedCount H w < rootedCount H p.src) :
      ∃ v : V, (v = x ∨ v = y) ∧
        let G' := G.deleteEdges {s(u, l)} ⊔ edge v l
        IsUnicyclic G' ∧
        (∀ z : V, (¬ (G.induce ({z}ᶜ : Set V)).Connected) ↔
          (¬ (G'.induce ({z}ᶜ : Set V)).Connected)) ∧
        cutCount G' = cutCount G ∧ connectedSetCount G' < connectedSetCount G := by
    have hu := p.onePoint.unicyclic_reattach H K hH hK w (p.graph_eq.symm ▸ hG)
    have hcut := p.onePoint.cut_reattach H K hH hK w hUcut hc
    have hcnt := p.onePoint.cutCount_reattach H K hH hK w hUcut hc
    have hlt' := p.onePoint.connectedSetCount_move_lt H K hK hlt
    rw [p.move_graph_eq] at hu
    rw [p.graph_eq, p.move_graph_eq] at hcut hcnt hlt'
    exact ⟨w.val, hw, hu, hcut, hcnt.symm, hlt'⟩
  rcases rootedCount_lt_of_incident_bridges hXY hXU hUY hbX hbY with h | h
  · exact finish X (Or.inl rfl) (base_cut hXU.ne hxcut) h
  · exact finish Y (Or.inr rfl) (base_cut hUY.ne.symm hycut) h

end D5.S3.Combinatorics.Graph.UnicyclicMinimization
