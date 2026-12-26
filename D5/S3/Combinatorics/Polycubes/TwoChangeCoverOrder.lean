/- GID: D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/TwoChangeCoverOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph]
   utility: none
   digest: Sparse membership sides classify two-change cover orders by their forced cyclic neighbors. -/

import D5.S3.Combinatorics.Polycubes.IntervalRowFiber
import D5.S3.Combinatorics.Graph.LinearForests.TreePathCuts
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Order.Preorder.Finite

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.TwoChangeCoverOrder

open Finset
open scoped Sym2
open D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open D5.S3.Combinatorics.Polycubes.MembershipParityFill

private def cyclicChanges {V : Type*} [Fintype V] (p : V → Bool) (σ : Equiv.Perm V) : Nat :=
  (univ.filter fun v => p v ≠ p (σ v)).card

/-- Across a permutation, the number of exits from one side equals the number of entries. -/
private theorem cut_balance {V : Type*} [Fintype V] (p : V → Bool) (σ : Equiv.Perm V) :
    cyclicChanges p σ = 2 * (univ.filter fun v => p v = true ∧ p (σ v) = false).card := by
  classical
  let out := univ.filter fun v => p v = true ∧ p (σ v) = false
  let inb := univ.filter fun v => p v = false ∧ p (σ v) = true
  let keep := univ.filter fun v => p v = true ∧ p (σ v) = true
  have split (a b c : Finset V) (h : a ∪ b = c) (hd : Disjoint a b) :
      c.card = a.card + b.card := by
    rw [← h, card_union_of_disjoint hd]
  have hchanges : (cyclicChanges p σ) = out.card + inb.card := by
    apply split
    · ext v
      cases hp : p v <;> cases hσ : p (σ v) <;> simp [out, inb, hp, hσ]
    · rw [disjoint_left]
      intro v
      cases hp : p v <;> simp [out, inb, hp]
  have hleft : (univ.filter fun v => p v = true).card = out.card + keep.card := by
    apply split
    · ext v
      cases hp : p v <;> cases hσ : p (σ v) <;> simp [out, keep, hp, hσ]
    · rw [disjoint_left]
      intro v
      cases hs : p (σ v) <;> simp [out, keep, hs]
  have hright : (univ.filter fun v => p (σ v) = true).card = inb.card + keep.card := by
    apply split
    · ext v
      cases hp : p v <;> cases hσ : p (σ v) <;> simp [inb, keep, hp, hσ]
    · rw [disjoint_left]
      intro v
      cases hp : p v <;> simp [inb, keep, hp]
  have hcard : (univ.filter fun v => p (σ v) = true).card =
      (univ.filter fun v => p v = true).card := card_equiv σ (by simp)
  calc
    cyclicChanges p σ = out.card + inb.card := hchanges
    _ = 2 * out.card := by omega
    _ = _ := rfl

private theorem closing_edge {m : ℕ} (p : Fin (m + 1) → Bool) :
    cyclicChanges p (finRotate (m + 1)) =
      (changes (fun i (_ : Unit) => p i) ()).card + if p (Fin.last m) ≠ p 0 then 1 else 0 := by
  have rot (i : Fin m) : finRotate (m + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  unfold cyclicChanges changes
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [rot, finRotate_last]

/-- The closing edge adds at most one change and makes the count even. -/
private theorem closing_preserves_two {m : ℕ} (p : Fin (m + 1) → Bool) :
    cyclicChanges p (finRotate (m + 1)) ≤ 2 ↔ (changes (fun i (_ : Unit) => p i) ()).card ≤ 2 := by
  have h := cut_balance p (finRotate (m + 1))
  rw [closing_edge p] at h ⊢
  let closing : ℕ := if p (Fin.last m) ≠ p 0 then 1 else 0
  change _ + closing = _ at h
  change _ + closing ≤ 2 ↔ _
  have hclosing : closing ≤ 1 := by
    dsimp [closing]
    split <;> omega
  omega

private def bitSide {V : Type*} [Fintype V] (p : V → Bool) (b : Bool) : Finset V :=
  univ.filter fun x => p x = b

private theorem count_exit {V : Type*} [Fintype V] [DecidableEq V] (p : V → Bool) (σ : Equiv.Perm V) (b : Bool) :
    cyclicChanges p σ = 2 * ((bitSide p b).filter fun v => σ v ∉ bitSide p b).card := by
  let q : V → Bool := fun v => decide (p v = b)
  have hcount : cyclicChanges p σ = cyclicChanges q σ := by
    unfold cyclicChanges
    congr 1
    ext v
    cases h1 : p v <;> cases h2 : p (σ v) <;> cases b <;> simp [q, h1, h2]
  rw [hcount, cut_balance]
  congr 1
  apply congrArg Finset.card
  ext v
  simp [q, bitSide]

private theorem small_side {V : Type*} [Fintype V] [DecidableEq V] (p : V → Bool) (σ : Equiv.Perm V) (b : Bool)
    (h : (bitSide p b).card ≤ 1) : cyclicChanges p σ ≤ 2 := by
  rw [count_exit p σ b]
  have := card_filter_le (bitSide p b) (fun v => σ v ∉ bitSide p b)
  omega

private theorem pair_side {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Bool) (σ : Equiv.Perm V) (b : Bool) (hfix : ∀ v, σ v ≠ v)
    {x y : V} (hne : x ≠ y) (hs : bitSide p b = {x, y}) :
    cyclicChanges p σ ≤ 2 ↔ σ x = y ∨ σ y = x := by
  rw [count_exit p σ b, hs]
  by_cases hxy : σ x = y <;> by_cases hyx : σ y = x <;>
    simp [Finset.filter_insert, hne, hfix x, hfix y, hxy, hyx]
  all_goals exact (card_filter_le _ _).trans (by simp)

private theorem column_iff {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → Bool) (σ : Equiv.Perm V) (hfix : ∀ v, σ v ≠ v)
    (hs : ∃ b, (bitSide p b).card ≤ 2) :
    cyclicChanges p σ ≤ 2 ↔
      ∀ b x y, x ≠ y → bitSide p b = {x, y} → σ x = y ∨ σ y = x := by
  constructor
  · intro h b x y hne hpair
    exact (pair_side p σ b hfix hne hpair).mp h
  · intro pairs
    obtain ⟨b, hb⟩ := hs
    by_cases small : (bitSide p b).card ≤ 1
    · exact small_side p σ b small
    · obtain ⟨x, y, hne, hpair⟩ := card_eq_two.mp (show (bitSide p b).card = 2 by omega)
      exact (pair_side p σ b hfix hne hpair).mpr (pairs b x y hne hpair)

private def forcedGraph {V C : Type*} [Fintype V] [DecidableEq V]
    (member : V → C → Bool) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ g b, bitSide (fun v => member v g) b = {x, y}
  symm := by
    constructor
    rintro x y ⟨hne, g, b, hside⟩
    exact ⟨hne.symm, g, b, by rw [hside, Finset.pair_comm]⟩
  loopless := ⟨fun x h => h.1 rfl⟩

private theorem cyclic_pair {n : ℕ} (x y : Fin (n + 3)) :
    (SimpleGraph.cycleGraph (n + 3)).Adj x y ↔
      finRotate (n + 3) x = y ∨ finRotate (n + 3) y = x := by
  rw [SimpleGraph.cycleGraph_adj (n := n + 1), finRotate_apply, finRotate_apply]
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  constructor
  · rintro (h | h)
    · exact Or.inr (by simpa [add_comm] using h.symm)
    · exact Or.inl (by simpa [add_comm] using h.symm)
  · rintro (h | h)
    · exact Or.inr (by simpa [add_comm] using h.symm)
    · exact Or.inl (by simpa [add_comm] using h.symm)

private theorem fixed_order_iff {C : Type*} {n : ℕ}
    (member : Fin (n + 3) → C → Bool)
    (hs : ∀ g, ∃ b, (bitSide (fun v => member v g) b).card ≤ 2) :
    (∀ g, (changes member g).card ≤ 2) ↔
      forcedGraph member ≤ SimpleGraph.cycleGraph (n + 3) := by
  have hfix (v : Fin (n + 3)) : finRotate (n + 3) v ≠ v := by
    rw [finRotate_apply]
    intro he
    have h : (1 : Fin (n + 3)) = 0 := add_left_cancel (he.trans (add_zero v).symm)
    simp at h
  have datum (g : C) : (changes member g).card ≤ 2 ↔
      ∀ b x y, x ≠ y → bitSide (fun v => member v g) b = {x, y} →
        finRotate (n + 3) x = y ∨ finRotate (n + 3) y = x := by
    change (changes (fun i (_ : Unit) => member i g) ()).card ≤ 2 ↔ _
    rw [← closing_preserves_two (m := n + 2) (fun v => member v g)]
    exact column_iff _ _ hfix (hs g)
  constructor
  · intro good x y edge
    obtain ⟨hne, g, b, hside⟩ := edge
    exact (cyclic_pair x y).mpr ((datum g).mp (good g) b x y hne hside)
  · intro le g
    apply (datum g).mpr
    intro b x y hne hpair
    exact (cyclic_pair x y).mp (le ⟨hne, g, b, hpair⟩)

private theorem row_change_iff {V C : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (member : V → C → Bool)
    (hs : ∀ g, ∃ b, (bitSide (fun v => member v g) b).card ≤ 2)
    (order : Fin (n + 3) ≃ V) :
    (∀ g, (changes (fun i => member (order i)) g).card ≤ 2) ↔
      (forcedGraph member).comap order ≤ SimpleGraph.cycleGraph (n + 3) := by
  have transport (g : C) (b : Bool) : (bitSide (fun i => member (order i) g) b).map
      order.toEmbedding = bitSide (fun v => member v g) b := by
    ext v
    obtain ⟨v, rfl⟩ := order.surjective v
    simp [bitSide]
  have adj :
      forcedGraph (fun i => member (order i)) = (forcedGraph member).comap order := by
    ext x y
    change (x ≠ y ∧ ∃ g b, bitSide (fun i => member (order i) g) b = {x, y}) ↔
      (order x ≠ order y ∧ ∃ g b, bitSide (fun v => member v g) b = {order x, order y})
    rw [show (order x ≠ order y) ↔ x ≠ y from not_congr order.injective.eq_iff]
    apply and_congr_right
    intro hne
    constructor
    · rintro ⟨g, b, he⟩
      exact ⟨g, b, by rw [← transport, he]; simp⟩
    · rintro ⟨g, b, he⟩
      refine ⟨g, b, Finset.map_injective (f := order.toEmbedding) ?_⟩
      rw [transport, he]
      simp
  rw [← adj]
  apply fixed_order_iff
  intro g
  obtain ⟨b, hb⟩ := hs g
  refine ⟨b, ?_⟩
  rw [← card_map (f := order.toEmbedding), transport]
  exact hb

open SimpleGraph in
private theorem component_end {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hforest : H.IsAcyclic) (v : V) :
    ∃ x : V, H.Reachable v x ∧ (H.neighborSet x).ncard ≤ 1 := by
  classical
  let C := H.connectedComponentMk v
  let K := C.toSimpleGraph
  have hTree : K.IsTree := ⟨C.connected_toSimpleGraph, hforest.induce C.supp⟩
  have degree_eq (x : C) : K.degree x = (H.neighborSet x.val).ncard := by
    rw [← ncard_neighborSet]
    apply Set.ncard_congr (fun y _ => y.val)
    · intro y hy
      exact hy
    · intro y _ z _ hyz
      exact Subtype.ext hyz
    · intro y hy
      refine ⟨⟨y, ?_⟩, hy, rfl⟩
      exact ConnectedComponent.eq.mpr hy.reachable.symm |>.trans x.property
  cases subsingleton_or_nontrivial C with
  | inl h =>
    let x : C := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
    refine ⟨x.val, .rfl, ?_⟩
    rw [← degree_eq x]
    rw [← ncard_neighborSet]
    have hEmpty : K.neighborSet x = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact K.loopless.irrefl x (Subsingleton.elim y x ▸ hy)
    rw [hEmpty, Set.ncard_empty]
    exact Nat.zero_le _
  | inr h =>
    obtain ⟨x, hx⟩ := hTree.exists_vert_degree_one_of_nontrivial
    exact ⟨x.val, (ConnectedComponent.eq.mp x.property).symm, by rw [← degree_eq x, hx]⟩

open SimpleGraph in
private theorem degree_after_join {V : Type*} [Finite V] {H : SimpleGraph V} {u v : V}
    (hu : (H.neighborSet u).ncard ≤ 1) (hv : (H.neighborSet v).ncard ≤ 1)
    (h : ∀ x, (H.neighborSet x).ncard ≤ 2) :
    ∀ x, ((H ⊔ edge u v).neighborSet x).ncard ≤ 2 := by
  intro x
  rw [neighborSet_sup]
  by_cases hxu : x = u
  · subst x
    have sub : (edge u v).neighborSet u ⊆ {v} := by
      intro y hy
      rw [mem_neighborSet, edge_adj] at hy
      simpa using hy.1.elim And.right (fun hvu => hvu.2.trans hvu.1)
    have card := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at card
    simpa using (Set.ncard_union_le (H.neighborSet u) ((edge u v).neighborSet u)).trans
      (Nat.add_le_add hu card)
  by_cases hxv : x = v
  · subst x
    have sub : (edge u v).neighborSet v ⊆ {u} := by
      intro y hy
      rw [mem_neighborSet, edge_adj] at hy
      simpa using hy.1.elim (fun hvu => hvu.2.trans hvu.1) And.right
    have card := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at card
    simpa using (Set.ncard_union_le (H.neighborSet v) ((edge u v).neighborSet v)).trans
      (Nat.add_le_add hv card)
  have hnil : (edge u v).neighborSet x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    rw [mem_neighborSet, edge_adj] at hy
    exact hy.1.elim (fun h' => hxu h'.1) (fun h' => hxv h'.1)
  simpa [hnil] using h x

open SimpleGraph in
/-- A maximal acyclic extension of degree at most two connects all the components. -/
private theorem extend_forest {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hf : G.IsAcyclic) (hd : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    ∃ H ≥ G, H.IsTree ∧ ∀ v, (H.neighborSet v).ncard ≤ 2 := by
  classical
  let forest := {H : SimpleGraph V | G ≤ H ∧ H.IsAcyclic ∧ ∀ v, (H.neighborSet v).ncard ≤ 2}
  obtain ⟨H, hH⟩ := (Set.toFinite forest).exists_maximal ⟨G, le_rfl, hf, hd⟩
  obtain ⟨hGH, hAc, hDeg⟩ := hH.prop
  refine ⟨H, hGH, ⟨?_, hAc⟩, hDeg⟩
  apply Connected.mk
  intro x y
  by_contra hxy
  obtain ⟨u, hxu, hu⟩ := component_end H hAc x
  obtain ⟨v, hyv, hv⟩ := component_end H hAc y
  have hn : ¬ H.Reachable u v := fun path => hxy (hxu.trans (path.trans hyv.symm))
  let J := H ⊔ edge u v
  have hHJ : H ≤ J := le_sup_left
  have hJ : J ∈ forest := ⟨hGH.trans hHJ, hAc.sup_edge_of_not_reachable hn,
    degree_after_join hu hv hDeg⟩
  have hJH : J ≤ H := hH.le_of_ge hJ hHJ
  have hne : u ≠ v := fun e => hn (e ▸ .rfl)
  have hnew : J.Adj u v := Or.inr ((edge_adj u v u v).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  exact hn (hJH hnew).reachable

open SimpleGraph in
/-- A cycle inside a connected cycle graph uses every edge. -/
private theorem cycle_subgraph_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (le : G ≤ H) (hc : H.Connected) (cycles : H.IsCycles) (hf : ¬ G.IsAcyclic) : G = H := by
  classical
  obtain ⟨u, p, hp⟩ : ∃ u, ∃ p : G.Walk u u, p.IsCycle := by
    simpa only [IsAcyclic, not_forall, Classical.not_not] using hf
  let q := p.mapLe le
  have hq : q.IsCycle := (Walk.isCycle_mapLe le).mpr hp
  have closed : ∀ {v w}, v ∈ q.toSubgraph.verts → H.Adj v w → w ∈ q.toSubgraph.verts := by
    intro v w hv hadj
    exact q.toSubgraph.edge_vert ((hq.adj_toSubgraph_iff_of_isCycles cycles hv w).mpr hadj).symm
  have spanning (x : V) : x ∈ q.toSubgraph.verts := by
    by_contra hout
    obtain ⟨path⟩ := hc u x
    obtain ⟨d, _, hv, hw⟩ := path.exists_boundary_dart q.toSubgraph.verts
      q.start_mem_verts_toSubgraph hout
    exact hw (closed hv d.adj)
  refine le_antisymm le ?_
  intro v w hvw
  have hOn := (hq.adj_toSubgraph_iff_of_isCycles cycles (spanning v) w).mpr hvw
  have hEdge := Walk.adj_toSubgraph_iff_mem_edges.mp hOn
  have hEdgeG : s(v, w) ∈ p.edges := by
    simpa [q, Walk.mapLe, Walk.edges_map, Hom.coe_ofLE] using hEdge
  exact p.edges_subset_edgeSet hEdgeG

open SimpleGraph in
private theorem necessary_cycle_condition {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (order : Fin (n + 3) ≃ V)
    (le : G.comap order ≤ cycleGraph (n + 3)) :
    (∀ v, (G.neighborSet v).ncard ≤ 2) ∧
      (G.IsAcyclic ∨ G.comap order = cycleGraph (n + 3)) := by
  have degree (v : V) : (G.neighborSet v).ncard ≤ 2 := by
    obtain ⟨i, rfl⟩ := order.surjective v
    have hc : (G.comap order).neighborSet i ⊆ (cycleGraph (n + 3)).neighborSet i := fun _ h => le h
    have hcard : ((G.comap order).neighborSet i).ncard = (G.neighborSet (order i)).ncard := by
      apply Set.ncard_congr (fun j _ => order j)
      · exact fun _ h => h
      · exact fun _ _ _ _ h => order.injective h
      · intro y hy
        obtain ⟨j, rfl⟩ := order.surjective y
        exact ⟨j, hy, rfl⟩
    rw [← hcard]
    exact (Set.ncard_le_ncard hc).trans (by rw [ncard_neighborSet, cycleGraph_degree_three_le])
  refine ⟨degree, ?_⟩
  by_cases hG : G.IsAcyclic
  · exact Or.inl hG
  · right
    apply cycle_subgraph_eq le (connected_cycleGraph_add_one (n := n + 2))
    · intro i _
      exact (ncard_neighborSet ..).trans cycleGraph_degree_three_le
    · exact fun h => hG ((Iso.comap order G).isAcyclic_iff.mp h)

open SimpleGraph in
private theorem extends_to_cycle {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (hn : Fintype.card V = n + 3)
    (hf : G.IsAcyclic) (hd : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    ∃ order : Fin (n + 3) ≃ V, G.comap order ≤ cycleGraph (n + 3) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨H, hGH, ht, hdH⟩ := extend_forest G hf hd
  obtain ⟨m, ⟨e⟩⟩ := OneJoinedPathTrees.path_of_degree_le_two ht hdH
  have hm : m + 1 = n + 3 := by
    have hcard := Fintype.card_congr e.toEquiv
    simpa [hn] using hcard
  rw [hm] at e
  refine ⟨e.toEquiv, ?_⟩
  intro x y adj
  apply pathGraph_le_cycleGraph
  exact e.map_rel_iff.mp (hGH adj)

open SimpleGraph in
private theorem classification {V C : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (member : V → C → Bool) (hn : Fintype.card V = n + 3)
    (hs : ∀ g, ∃ b, (bitSide (fun v => member v g) b).card ≤ 2) :
    (∃ order : Fin (n + 3) ≃ V, ∀ g, (changes (fun i => member (order i)) g).card ≤ 2) ↔
      (∀ v, ((forcedGraph member).neighborSet v).ncard ≤ 2) ∧
        ((forcedGraph member).IsAcyclic ∨
          ∃ order : Fin (n + 3) ≃ V, (forcedGraph member).comap order = cycleGraph (n + 3)) := by
  let G := forcedGraph member
  constructor
  · rintro ⟨order, good⟩
    have hle := (row_change_iff member hs order).mp good
    obtain ⟨hd, hf | hc⟩ := necessary_cycle_condition G order hle
    · exact ⟨hd, Or.inl hf⟩
    · exact ⟨hd, Or.inr ⟨order, hc⟩⟩
  · rintro ⟨hd, hf | ⟨order, he⟩⟩
    · obtain ⟨order, hle⟩ := extends_to_cycle G hn hf hd
      exact ⟨order, (row_change_iff member hs order).mpr hle⟩
    · exact ⟨order, (row_change_iff member hs order).mpr (le_of_eq he)⟩

private def coverBit {k : ℕ} (cover : Finset (Finset (Fin k)))
    (v : ↥cover) (g : ↥(groups cover)) : Bool :=
  decide (v.val ∈ g.val)

/-- The cover rows whose membership in an occupied mask has the specified bit. -/
def membershipSide {k : ℕ} (cover : Finset (Finset (Fin k)))
    (g : ↥(groups cover)) (b : Bool) : Finset ↥cover :=
  bitSide (fun v => coverBit cover v g) b

/-- Each two-row membership side forces its pair of rows to be cyclic neighbors. -/
def forcedNeighbors {k : ℕ} (cover : Finset (Finset (Fin k))) : SimpleGraph ↥cover :=
  forcedGraph (coverBit cover)

open SimpleGraph in
/-- For at least three cover rows, if each occupied mask has a side of size at most two,
a two-change order exists exactly when the forced-neighbor graph has degree at most two
and is acyclic or is a spanning cycle. -/
theorem grouped_two_change_order_iff {k n : ℕ} (cover : Finset (Finset (Fin k)))
    (size : cover.card = n + 3)
    (small : ∀ g : ↥(groups cover), ∃ b, (membershipSide cover g b).card ≤ 2) :
    (∃ order : Fin (n + 3) ≃ ↥cover, ∀ g, (changes (groupMember order) g).card ≤ 2) ↔
      (∀ v, ((forcedNeighbors cover).neighborSet v).ncard ≤ 2) ∧
        ((forcedNeighbors cover).IsAcyclic ∨
          ∃ order : Fin (n + 3) ≃ ↥cover,
            (forcedNeighbors cover).comap order = cycleGraph (n + 3)) := by
  exact classification (coverBit cover) (by simpa using size) small

end D5.S3.Combinatorics.Polycubes.TwoChangeCoverOrder
