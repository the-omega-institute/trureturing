/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/CoreGeometry
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Deepest obstructions and endpoint covers of the incidence core. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.FlowerNormalization
import D5.S3.Combinatorics.Graph.BlockIncidence.Sectors
import D5.S3.Combinatorics.Graph.LinearForests.TreePathCuts

/-! # Deepest obstructions and endpoint covers of the incidence core -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open Finset SimpleGraph
open UnicyclicMinimization
open scoped Sym2

universe u

namespace Implementation

noncomputable def flowerMass {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) (v : V) : ℕ :=
  Nat.card (D.flower v) - 1

/-- An obstruction to a chain is a large inner block, a branching cut, or
an internal cut supporting a leaf block. -/
def badCoreNode {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (x : D.coreNodes) : Prop :=
  match x.val with
  | .inl v => 3 ≤ OneJoinedPathTrees.degree (coreGraph D) x ∨
      (2 ≤ OneJoinedPathTrees.degree (coreGraph D) x ∧ ∃ i, D.IsLeafAt v i)
  | .inr i => 3 ≤ Nat.card (D.bag i)

private theorem coreBlock_degree_le_card {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (i : D.Index) (hi : D.IsInnerBlock i) :
    OneJoinedPathTrees.degree (coreGraph D) ⟨.inr i, hi⟩ ≤ Nat.card (D.bag i) := by
  let f : (coreGraph D).neighborSet ⟨.inr i, hi⟩ → D.bag i := fun
    | ⟨⟨.inl v, _⟩, hv⟩ => ⟨v, hv⟩
    | ⟨⟨.inr _, _⟩, hv⟩ => hv.elim
  rw [OneJoinedPathTrees.degree, Set.ncard_def]
  apply Nat.card_le_card_of_injective f
  rintro ⟨⟨v | j, hv⟩, ha⟩ ⟨⟨w | k, hw⟩, hb⟩ he
  · exact Subtype.ext (Subtype.ext (congrArg Sum.inl (congrArg Subtype.val he)))
  · exact hb.elim
  · exact ha.elim
  · exact ha.elim

private theorem goodCoreNode_degree_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {x : D.coreNodes} (hx : ¬ badCoreNode D x) :
    OneJoinedPathTrees.degree (coreGraph D) x ≤ 2 := by
  rcases x with ⟨v | i, h⟩
  · change ¬ (3 ≤ OneJoinedPathTrees.degree (coreGraph D) ⟨.inl v, h⟩ ∨ _) at hx
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun hd => hx (Or.inl hd)))
  · change ¬ 3 ≤ Nat.card (D.bag i) at hx
    exact (coreBlock_degree_le_card D i h).trans (by omega)

theorem flowerMass_pos_of_leaf {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {v : V} {i : D.Index} (hi : D.IsLeafAt v i) :
    1 ≤ flowerMass D v := by
  have hsub : D.bag i ⊆ D.flower v := fun w hw =>
    Set.mem_insert_of_mem _ ⟨i, hi, hw⟩
  have hcard := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hblock := (D.block i).card
  unfold flowerMass
  omega

private theorem largest_core_leaf {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hc : 2 ≤ cutCount G) :
    ∃ (r : V) (hr : InTwoBags D.bag r),
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D r hr) = 1 ∧
      1 ≤ flowerMass D r ∧
      ∀ (v : V) (hv : InTwoBags D.bag v),
        OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hv) = 1 →
        flowerMass D v ≤ flowerMass D r := by
  classical
  let C := {v : V // Score.IsCut G v}
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (show 1 < Nat.card C from hc)
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  let f (v : C) := coreCut D v.val ((D.cut_iff _).mp v.property)
  have hf : Function.Injective f := by
    intro v w h
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
  let : Nontrivial D.coreNodes := ⟨⟨f a, f b, fun h => hab (hf h)⟩⟩
  let : Finite D.Index := D.finiteIndex
  let := Fintype.ofFinite D.coreNodes
  let := Fintype.ofFinite C
  let : DecidableRel (coreGraph D).Adj := Classical.decRel _
  let : Finite (coreGraph D).edgeSet := Subtype.finite
  have hT := D.core_isTree ((D.cut_iff _).mp a.property)
  obtain ⟨x, y, hxy, hx, hy⟩ := hT.exists_ne_and_degree_eq_one
  have hx' : OneJoinedPathTrees.degree (coreGraph D) x = 1 := by
    simpa only [OneJoinedPathTrees.degree, SimpleGraph.ncard_neighborSet] using hx
  obtain ⟨u, hu, huc, _⟩ := coreLeaf_cut D x hx'
  have hux : f ⟨u, (D.cut_iff u).mpr huc⟩ = x := Subtype.ext hu.symm
  let leaves := Finset.univ.filter (fun v : C =>
    OneJoinedPathTrees.degree (coreGraph D) (f v) = 1)
  have hleaves : leaves.Nonempty :=
    ⟨⟨u, (D.cut_iff u).mpr huc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux ▸ hx'⟩⟩
  obtain ⟨r, hr, hrmax⟩ := leaves.exists_max_image (fun v => flowerMass D v.val) hleaves
  have hrdeg := (Finset.mem_filter.mp hr).2
  obtain ⟨v, hv, _, i, hi⟩ := coreLeaf_cut D (f r) hrdeg
  have he : r.val = v := Sum.inl.inj hv
  have hmass : 1 ≤ flowerMass D r.val := he.symm ▸ flowerMass_pos_of_leaf D hi
  refine ⟨r.val, (D.cut_iff _).mp r.property, hrdeg, hmass, fun w hw hwdeg => ?_⟩
  exact hrmax ⟨w, (D.cut_iff w).mpr hw⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwdeg⟩)

theorem two_vertex_bag_eq_pair {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {i : D.Index} {v w : V}
    (hcard : Nat.card (D.bag i) = 2) (hv : v ∈ D.bag i) (hw : w ∈ D.bag i) (hne : v ≠ w) :
    D.bag i = {v, w} := by
  symm
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hv
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hw
  · rw [Set.ncard_pair hne]
    exact hcard.le

private theorem bridge_of_two_vertex_block {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {i : D.Index} {v w : V}
    (hcard : Nat.card (D.bag i) = 2) (hv : v ∈ D.bag i) (hw : w ∈ D.bag i) (hne : v ≠ w) :
    G.Adj v w ∧ G.IsBridge s(v, w) := by
  have hbag := two_vertex_bag_eq_pair D hcard hv hw hne
  have ha : G.Adj v w := by
    let a : D.bag i := ⟨v, hv⟩
    let b : D.bag i := ⟨w, hw⟩
    let : Nontrivial (D.bag i) := ⟨⟨a, b, fun e => hne (congrArg Subtype.val e)⟩⟩
    obtain ⟨x, hx⟩ := (D.block i).connected.preconnected.exists_adj_of_nontrivial a
    have hax : G.Adj v x.val := hx
    have hmem : x.val ∈ ({v, w} : Set V) :=
      Eq.mp (congrArg (fun S : Set V => x.val ∈ S) hbag) x.property
    have hxmem : x.val = v ∨ x.val = w :=
      Set.mem_insert_iff.mp hmem
    rwa [hxmem.resolve_left hax.ne.symm] at hax
  let T := incidenceGraph D.bag
  have he : T.Adj (.inl v) (.inr i) := hv
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp D.isTree.isAcyclic he
  let split := BridgeSplit.ofBridge he hb
  have hwout : Sum.inl w ∉ split.side := by
    intro h
    have hwi : T.Adj (.inl w) (.inr i) := hw
    exact hne (Sum.inl.inj ((split.cross h split.target).mp hwi).1).symm
  refine ⟨ha, SimpleGraph.isBridge_iff.mpr (fun h => hwout ?_)⟩
  have hstay : ∀ ⦃a b : V⦄, (G.deleteEdges {s(v, w)}).Adj a b →
      Sum.inl a ∈ split.side → Sum.inl b ∈ split.side := by
    intro a b hab has
    obtain ⟨hab, hdeleted⟩ := SimpleGraph.deleteEdges_adj.mp hab
    obtain ⟨j, haj, hbj⟩ := D.cover_edge hab
    by_contra hbs
    by_cases hjs : Sum.inr j ∈ split.side
    · have hjb : T.Adj (.inr j) (.inl b) := hbj
      exact Sum.inr_ne_inl ((split.cross hjs hbs).mp hjb).1
    · have haj' : T.Adj (.inl a) (.inr j) := haj
      obtain ⟨eav, eji⟩ := (split.cross has hjs).mp haj'
      have eav : a = v := Sum.inl.inj eav
      have hbi : b ∈ D.bag i := Sum.inr.inj eji ▸ hbj
      rw [hbag, Set.mem_insert_iff, Set.mem_singleton_iff] at hbi
      have ebw := hbi.resolve_left (by simpa only [eav] using hab.ne.symm)
      exact hdeleted (by simp only [eav, ebw, Set.mem_singleton_iff])
  have stays {a : V} (h : (G.deleteEdges {s(v, w)}).Reachable v a) :
      Sum.inl a ∈ split.side := by
    have hwalk := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
    clear h
    induction hwalk with
    | refl => exact split.source
    | tail _ hlast ih => exact hstay hlast ih
  exact stays h

/-- The vertices on the child side of a core edge, after deleting that edge. -/
private def coreSector {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (b c : D.coreNodes) : Set D.coreNodes :=
  {x | ((coreGraph D).deleteEdges {s(b, c)}).Reachable c x}

theorem dist_lt_of_mem_bridge_sector {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r b c x : W} (hbc : T.Adj b c) (hout : T.dist r b < T.dist r c)
    (hx : (T.deleteEdges {s(b, c)}).Reachable c x) : T.dist r b < T.dist r x := by
  classical
  let H := T.deleteEdges {s(b, c)}
  have hb : ¬ H.Reachable b c :=
    SimpleGraph.isBridge_iff.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hbc)
  have hroot : ¬ H.Reachable r c := by
    intro hrc
    obtain ⟨p, _, hp⟩ := hT.connected.exists_path_of_dist r b
    have he := p.mem_edges_of_not_reachable_deleteEdges (fun h => hb (h.symm.trans hrc))
    have hm := p.snd_mem_support_of_mem_edges he
    have hle := (SimpleGraph.dist_le (p.takeUntil c hm)).trans (p.length_takeUntil_le_length hm)
    omega
  have hcross : ¬ H.Reachable r x := fun h => hroot (h.trans hx.symm)
  obtain ⟨p, _, hp⟩ := hT.connected.exists_path_of_dist r x
  have he := p.mem_edges_of_not_reachable_deleteEdges hcross
  have hm := p.snd_mem_support_of_mem_edges he
  have hle := (SimpleGraph.dist_le (p.takeUntil c hm)).trans (p.length_takeUntil_le_length hm)
  omega

structure CoreSectorPath {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (b c : D.coreNodes) : Prop where
  good : ∀ x ∈ coreSector D b c, ¬ badCoreNode D x
  bridges : ∀ i (hi : D.IsInnerBlock i), (⟨.inr i, hi⟩ : D.coreNodes) ∈ coreSector D b c →
    ∃ v w : V, v ≠ w ∧ InTwoBags D.bag v ∧ InTwoBags D.bag w ∧
      D.bag i = {v, w} ∧ G.Adj v w ∧ G.IsBridge s(v, w)
  entry_degree : OneJoinedPathTrees.degree ((coreGraph D).induce (coreSector D b c))
    ⟨c, SimpleGraph.Reachable.rfl⟩ ≤ 1
  path : ∃ n, Nonempty (SimpleGraph.pathGraph (n + 1) ≃g (coreGraph D).induce (coreSector D b c))

/-- A sector beyond a deepest obstruction is a path. Every inner block
in it is a bridge, and its internal cuts carry no flower. -/
theorem deepest_core_sector {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r b c : D.coreNodes} (hT : (coreGraph D).IsTree)
    (hmax : ∀ x, badCoreNode D x → (coreGraph D).dist r x ≤ (coreGraph D).dist r b)
    (hbc : (coreGraph D).Adj b c) (hout : (coreGraph D).dist r b < (coreGraph D).dist r c) :
    CoreSectorPath D b c := by
  let : Finite D.Index := D.finiteIndex
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hbc
  have hgood (x : D.coreNodes) (hx : x ∈ coreSector D b c) : ¬ badCoreNode D x :=
    fun hbad => (not_lt_of_ge (hmax x hbad)) (dist_lt_of_mem_bridge_sector hT hbc hout hx)
  refine ⟨hgood, fun i hi hx => ?_, ?_, ?_⟩
  · have hl := (D.block i).card
    have hu : ¬ 3 ≤ Nat.card (D.bag i) := hgood _ hx
    have hcard : Nat.card (D.bag i) = 2 := by omega
    obtain ⟨v, w, hne, hv, hw, hvc, hwc⟩ := hi
    exact ⟨v, w, hne, hvc, hwc, two_vertex_bag_eq_pair D hcard hv hw hne,
      bridge_of_two_vertex_block D hcard hv hw hne⟩
  · let x : coreSector D b c := ⟨c, SimpleGraph.Reachable.rfl⟩
    have hnot : b ∉ coreSector D b c :=
      fun h => (SimpleGraph.isBridge_iff.mp hb) h.symm
    have hle :
        OneJoinedPathTrees.degree ((coreGraph D).induce (coreSector D b c)) x ≤
          ((coreGraph D).neighborSet c \ {b}).ncard :=
      Set.ncard_le_ncard_of_injOn Subtype.val
        (fun y hy => ⟨hy, fun he => hnot
          ((congrArg (fun z => z ∈ coreSector D b c) (Set.mem_singleton_iff.mp he)).mp y.property)⟩)
        Subtype.val_injective.injOn
    have hcard := Set.ncard_sdiff_singleton_add_one
      (show b ∈ (coreGraph D).neighborSet c from hbc.symm)
    have hc := goodCoreNode_degree_le_two D (hgood c x.property)
    change ((coreGraph D).neighborSet c).ncard ≤ 2 at hc
    change OneJoinedPathTrees.degree ((coreGraph D).induce (coreSector D b c)) x ≤ 1
    omega
  · apply OneJoinedPathTrees.path_of_degree_le_two
    · refine ⟨?_, hT.isAcyclic.induce _⟩
      unfold coreSector
      rw [← BridgeSplit.ofBridge_compl_eq hT.connected hbc hb]
      exact (BridgeSplit.ofBridge_connected hT.connected hbc hb).2
    · intro x
      refine le_trans ?_ (goodCoreNode_degree_le_two D (hgood x.val x.property))
      exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn

abbrev actualCuts {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G) : Set V :=
  {v | InTwoBags D.bag v}

/-- If all inner blocks are bridges, adjacency between actual cuts is
represented by incidence with a common inner block. -/
private theorem actualCut_adj_iff {V : Type*} [Finite V] {G : SimpleGraph V} (D : BlockIncidence G)
    (hsmall : ∀ i, D.IsInnerBlock i → Nat.card (D.bag i) = 2) {a b : actualCuts D} :
    (G.induce (actualCuts D)).Adj a b ↔ a ≠ b ∧ ∃ i, a.val ∈ D.bag i ∧ b.val ∈ D.bag i := by
  refine ⟨fun h => ⟨h.ne, D.cover_edge h⟩, ?_⟩
  rintro ⟨hne, i, ha, hb⟩
  have hv : a.val ≠ b.val := fun h => hne (Subtype.ext h)
  exact (bridge_of_two_vertex_block D
    (hsmall i ⟨a.val, b.val, hv, ha, hb, a.property, b.property⟩) ha hb hv).1

private theorem actualCut_degree_eq_core {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hsmall : ∀ i, D.IsInnerBlock i → Nat.card (D.bag i) = 2)
    (a : actualCuts D) :
    OneJoinedPathTrees.degree (G.induce (actualCuts D)) a =
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D a.val a.property) := by
  classical
  let : Finite D.Index := D.finiteIndex
  let H := G.induce (actualCuts D)
  let A := H.neighborSet a
  let B := (coreGraph D).neighborSet (coreCut D a.val a.property)
  have inBag (b : A) := (actualCut_adj_iff D hsmall).mp b.property
  choose i hi using fun b : A => (inBag b).2
  have hne (b : A) : a.val ≠ b.val.val := fun e => (inBag b).1 (Subtype.ext e)
  have inner (b : A) : D.IsInnerBlock (i b) :=
    ⟨a.val, b.val.val, hne b, (hi b).1, (hi b).2, a.property, b.val.property⟩
  let f (b : A) : B := ⟨⟨.inr (i b), inner b⟩, (hi b).1⟩
  have hf : Function.Injective f := by
    intro b c he
    have hic : i b = i c := Sum.inr.inj (congrArg (fun x : B => x.val.val) he)
    have hbag := two_vertex_bag_eq_pair D (hsmall _ (inner b)) (hi b).1 (hi b).2 (hne b)
    have hc : c.val.val ∈ ({a.val, b.val.val} : Set V) := hbag ▸ hic.symm ▸ (hi c).2
    have hcb : c.val.val = b.val.val :=
      (Set.mem_insert_iff.mp hc).resolve_left (hne c).symm
    exact Subtype.ext (Subtype.ext hcb.symm)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨v | j, hj⟩, ha⟩
    · exact ha.elim
    · obtain ⟨v, w, hvw, hv, hw, hvc, hwc⟩ := hj
      have other : ∃ b : actualCuts D, a.val ≠ b.val ∧ b.val ∈ D.bag j := by
        by_cases hav : a.val = v
        · exact ⟨⟨w, hwc⟩, hav.trans_ne hvw, hw⟩
        · exact ⟨⟨v, hvc⟩, hav, hv⟩
      obtain ⟨b, hab, hb⟩ := other
      have hadj : H.Adj a b :=
        (actualCut_adj_iff D hsmall).mpr ⟨fun e => hab (congrArg Subtype.val e), j, ha, hb⟩
      let b' : A := ⟨b, hadj⟩
      have he := D.eq_index_of_mem_pair hab (hi b').1 (hi b').2 ha hb
      exact ⟨b', Subtype.ext (Subtype.ext (congrArg Sum.inr he))⟩
  change Nat.card A = Nat.card B
  exact Nat.card_congr (Equiv.ofBijective f ⟨hf, hsurj⟩)

/-- With only bridge inner blocks, connectivity of the incidence tree descends
to the induced graph on the actual cut vertices. -/
private theorem actualCut_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hsmall : ∀ i, D.IsInnerBlock i → Nat.card (D.bag i) = 2)
    (a : actualCuts D) : (G.induce (actualCuts D)).Connected := by
  let H := G.induce (actualCuts D)
  let T := coreGraph D
  let r := coreCut D a.val a.property
  have hT := D.core_isTree a.property
  let P (x : D.coreNodes) : Prop :=
    match x with
    | ⟨.inl w, hw⟩ => H.Reachable a ⟨w, hw⟩
    | ⟨.inr i, _⟩ => ∀ w : actualCuts D, w.val ∈ D.bag i → H.Reachable a w
  have step {x y : D.coreNodes} (h : T.Adj x y) (hx : P x) : P y := by
    rcases x with ⟨v | i, hv⟩ <;> rcases y with ⟨w | j, hw⟩
    · exact h.elim
    · intro b hb
      let v' : actualCuts D := ⟨v, hv⟩
      by_cases hbv : v' = b
      · exact hbv ▸ hx
      · exact (show H.Reachable a v' from hx).trans
          ((actualCut_adj_iff D hsmall).mpr ⟨hbv, j, h, hb⟩).reachable
    · exact hx ⟨w, hw⟩ h
    · exact h.elim
  have reach (b : actualCuts D) : H.Reachable a b := by
    have all {x : D.coreNodes} (h : T.Reachable r x) : P x := by
      have hwalk := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
      clear h
      induction hwalk with
      | refl => exact SimpleGraph.Reachable.rfl
      | tail _ he ih => exact step he ih
    exact all (hT.connected r (coreCut D b.val b.property))
  exact { preconnected := fun b c => (reach b).symm.trans (reach c), nonempty := ⟨a⟩ }

private theorem innerBlock_card_of_no_bad {V : Type*} {G : SimpleGraph V}
    (D : BlockIncidence G) (hgood : ∀ x, ¬ badCoreNode D x) (i : D.Index)
    (hi : D.IsInnerBlock i) : Nat.card (D.bag i) = 2 := by
  have lo := (D.block i).card
  have up : ¬ 3 ≤ Nat.card (D.bag i) := hgood ⟨.inr i, hi⟩
  omega

/-- In the absence of an obstruction, the induced graph on the original cut
vertices is a standard path with exactly the cut count as its order. -/
theorem actualCut_path_of_no_bad {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (a : actualCuts D) (hgood : ∀ x, ¬ badCoreNode D x) :
    Nonempty (SimpleGraph.pathGraph (cutCount G) ≃g G.induce (actualCuts D)) := by
  have hsmall := innerBlock_card_of_no_bad D hgood
  have htree : (G.induce (actualCuts D)).IsTree := by
    refine ⟨actualCut_connected D hsmall a, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
    intro x y hxy
    obtain ⟨hne, i, hx, hy⟩ := (actualCut_adj_iff D hsmall).mp hxy
    have hv : x.val ≠ y.val := fun e => hne (Subtype.ext e)
    have hi : D.IsInnerBlock i := ⟨x.val, y.val, hv, hx, hy, x.property, y.property⟩
    exact bridge_induce (bridge_of_two_vertex_block D (hsmall i hi) hx hy hv).2
  obtain ⟨n, ⟨e⟩⟩ := OneJoinedPathTrees.path_of_degree_le_two htree (fun x =>
    (actualCut_degree_eq_core D hsmall x).trans_le (goodCoreNode_degree_le_two D (hgood _)))
  let ec : (actualCuts D) ≃ {v : V // Score.IsCut G v} :=
    Equiv.subtypeEquivRight fun v => (D.cut_iff v).symm
  have he := Nat.card_congr (e.toEquiv.trans ec)
  rw [Nat.card_fin] at he
  change n + 1 = cutCount G at he
  exact ⟨he ▸ e⟩

private theorem path_degree_one_iff {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    OneJoinedPathTrees.degree (SimpleGraph.pathGraph n) x = 1 ↔ x.val = 0 ∨ x.val + 1 = n := by
  classical
  let H := SimpleGraph.pathGraph n
  change (H.neighborSet x).ncard = 1 ↔ _
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨y, hy⟩
    by_contra h
    have hlo : 0 < x.val := by omega
    have hup : x.val + 1 < n := by omega
    let a : Fin n := ⟨x.val - 1, by omega⟩
    let b : Fin n := ⟨x.val + 1, hup⟩
    have ha : a ∈ H.neighborSet x :=
      SimpleGraph.pathGraph_adj.mpr (Or.inr (show a.val + 1 = x.val by
        dsimp [a]
        omega))
    have hb : b ∈ H.neighborSet x := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have he := (Set.mem_singleton_iff.mp (hy ▸ ha)).trans
      (Set.mem_singleton_iff.mp (hy ▸ hb)).symm
    have hv := congrArg Fin.val he
    dsimp [a, b] at hv
    omega
  · rintro (hx | hx)
    · let y : Fin n := ⟨1, by omega⟩
      refine ⟨y, Set.ext fun z => ?_⟩
      change H.Adj x z ↔ z ∈ ({y} : Set (Fin n))
      rw [SimpleGraph.pathGraph_adj, Set.mem_singleton_iff, ← Fin.val_inj]
      dsimp [y]
      omega
    · let y : Fin n := ⟨x.val - 1, by omega⟩
      refine ⟨y, Set.ext fun z => ?_⟩
      change H.Adj x z ↔ z ∈ ({y} : Set (Fin n))
      rw [SimpleGraph.pathGraph_adj, Set.mem_singleton_iff, ← Fin.val_inj]
      dsimp [y]
      omega

theorem block_contains_cut {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (hG : G.Connected) (a : actualCuts D) (i : D.Index) :
    ∃ v : actualCuts D, v.val ∈ D.bag i := by
  obtain ⟨v⟩ := (D.block i).connected.nonempty
  by_contra h
  have stay {v w : V} (hv : v ∈ D.bag i) (hvw : G.Adj v w) : w ∈ D.bag i := by
    obtain ⟨j, hvj, hwj⟩ := D.cover_edge hvw
    by_cases e : i = j
    · exact e.symm ▸ hwj
    · exact (h ⟨⟨v, i, j, e, hv, hvj⟩, hv⟩).elim
  have all {w : V} (reach : Relation.ReflTransGen G.Adj v.val w) : w ∈ D.bag i := by
    induction reach with
    | refl => exact v.property
    | tail _ e ih => exact stay ih e
  exact h ⟨a, all ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (hG v.val a.val))⟩

structure EndpointFlowerCover {V : Type*} {G : SimpleGraph V} (D : BlockIncidence G)
    (a b : actualCuts D) : Prop where
  left_mass : 1 ≤ flowerMass D a.val
  right_mass : 1 ≤ flowerMass D b.val
  left_seam : D.flower a.val ∩ actualCuts D = {a.val}
  right_seam : D.flower b.val ∩ actualCuts D = {b.val}
  disjoint : Disjoint (D.flower a.val) (D.flower b.val)
  vertices : ∀ v : V, v ∈ actualCuts D ∨ v ∈ D.flower a.val ∨ v ∈ D.flower b.val
  edges : ∀ ⦃v w : V⦄, G.Adj v w →
    (v ∈ actualCuts D ∧ w ∈ actualCuts D) ∨
      (v ∈ D.flower a.val ∧ w ∈ D.flower a.val) ∨
      (v ∈ D.flower b.val ∧ w ∈ D.flower b.val)

/-- The induced cut path and the two endpoint flowers cover the graph.
Each flower meets the path precisely at its root. -/
theorem no_bad_endpoint_cover {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 2 ≤ cutCount G)
    (hgood : ∀ x, ¬ badCoreNode D x)
    (e : SimpleGraph.pathGraph (cutCount G) ≃g G.induce (actualCuts D)) :
    EndpointFlowerCover D (e ⟨0, by omega⟩) (e ⟨cutCount G - 1, by omega⟩) := by
  let first : Fin (cutCount G) := ⟨0, by omega⟩
  let last : Fin (cutCount G) := ⟨cutCount G - 1, by omega⟩
  let a := e first
  let b := e last
  have hsmall := innerBlock_card_of_no_bad D hgood
  have deg_at (j : Fin (cutCount G)) :
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D (e j).val (e j).property) =
        OneJoinedPathTrees.degree (SimpleGraph.pathGraph (cutCount G)) j :=
    (actualCut_degree_eq_core D hsmall (e j)).symm.trans (OneJoinedPathTrees.degree_iso _ e j)
  have hmass (j : Fin (cutCount G)) (hj : j.val = 0 ∨ j.val + 1 = cutCount G) :
      1 ≤ flowerMass D (e j).val := by
    have hd := (deg_at j).trans ((path_degree_one_iff hc j).mpr hj)
    obtain ⟨v, hv, _, i, hi⟩ := coreLeaf_cut D _ hd
    have he : (e j).val = v := Sum.inl.inj hv
    exact he.symm ▸ flowerMass_pos_of_leaf D hi
  have hab : a.val ≠ b.val := by
    intro he
    have h := congrArg Fin.val (e.injective (Subtype.ext he))
    change 0 = cutCount G - 1 at h
    omega
  have seam (r : actualCuts D) : D.flower r.val ∩ actualCuts D = {r.val} := by
    ext v
    refine ⟨fun ⟨hf, hcut⟩ => Set.mem_singleton_iff.mpr ?_, ?_⟩
    · by_contra h
      exact flower_mem_not_cut D r.property hf h hcut
    · intro h
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨Set.mem_insert _ _, r.property⟩
  have hdis : Disjoint (D.flower a.val) (D.flower b.val) := by
    rw [Set.disjoint_left]
    intro v hva hvb
    have hna : v ≠ a.val := fun h => flower_mem_not_cut D b.property hvb
      (h.trans_ne hab) (h.symm ▸ a.property)
    have hnb : v ≠ b.val := fun h => flower_mem_not_cut D a.property hva
      (h.trans_ne hab.symm) (h.symm ▸ b.property)
    obtain ⟨i, hi, hvi⟩ := (Set.mem_insert_iff.mp hva).resolve_left hna
    obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvb).resolve_left hnb
    have hij : i = j := by
      by_contra h
      exact flower_mem_not_cut D a.property hva hna ⟨i, j, h, hvi, hvj⟩
    exact hi.2 ⟨a.val, b.val, hab, hi.1, hij ▸ hj.1, a.property, b.property⟩
  have edges ⦃v w : V⦄ (hvw : G.Adj v w) :
      (v ∈ actualCuts D ∧ w ∈ actualCuts D) ∨
        (v ∈ D.flower a.val ∧ w ∈ D.flower a.val) ∨
        (v ∈ D.flower b.val ∧ w ∈ D.flower b.val) := by
    obtain ⟨i, hvi, hwi⟩ := D.cover_edge hvw
    by_cases hi : D.IsInnerBlock i
    · have hcard := hsmall i hi
      obtain ⟨x, y, hxy, hx, hy, hxc, hyc⟩ := hi
      have hs := two_vertex_bag_eq_pair D hcard hx hy hxy
      have all {z : V} (hz : z ∈ D.bag i) : z ∈ actualCuts D := by
        rcases Set.mem_insert_iff.mp (hs ▸ hz) with h | h
        · exact h.symm ▸ hxc
        · exact (Set.mem_singleton_iff.mp h).symm ▸ hyc
      exact Or.inl ⟨all hvi, all hwi⟩
    · obtain ⟨r, hr⟩ := block_contains_cut D hG a i
      have hleaf : D.IsLeafAt r.val i := ⟨hr, hi⟩
      let j := e.symm r
      have hej : e j = r := e.apply_symm_apply r
      have hlt : OneJoinedPathTrees.degree (coreGraph D) (coreCut D r.val r.property) < 2 := by
        apply Nat.lt_of_not_ge
        intro hd
        exact hgood (coreCut D r.val r.property) (Or.inr ⟨hd, i, hleaf⟩)
      have hpos : 0 < OneJoinedPathTrees.degree (coreGraph D) (coreCut D r.val r.property) := by
        obtain ⟨k, hk, hki⟩ := (core_flowers D r.property hc).1 r.val r.property
        let : Finite D.Index := D.finiteIndex
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨.inr k, hki⟩, hk⟩
      have hd : OneJoinedPathTrees.degree (coreGraph D) (coreCut D r.val r.property) = 1 := by omega
      have hdeg := (deg_at j).symm.trans (by simpa only [hej] using hd)
      have inFlower {z : V} (hz : z ∈ D.bag i) : z ∈ D.flower r.val :=
        Set.mem_insert_of_mem _ ⟨i, hleaf, hz⟩
      rcases (path_degree_one_iff hc j).mp hdeg with hj | hj
      · have hja : j = first := Fin.ext hj
        have har : a = r := (congrArg e hja.symm).trans hej
        exact Or.inr (Or.inl (by rw [har]; exact ⟨inFlower hvi, inFlower hwi⟩))
      · have hjb : j = last := Fin.ext (show j.val = cutCount G - 1 by omega)
        have hbr : b = r := (congrArg e hjb.symm).trans hej
        exact Or.inr (Or.inr (by rw [hbr]; exact ⟨inFlower hvi, inFlower hwi⟩))
  let : Nontrivial V := ⟨⟨a.val, b.val, hab⟩⟩
  have vertices (v : V) : v ∈ actualCuts D ∨ v ∈ D.flower a.val ∨ v ∈ D.flower b.val := by
    obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    rcases edges hvw with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  exact ⟨hmass first (Or.inl rfl), hmass last (Or.inr (by dsimp [last]; omega)),
    seam a, seam b, hdis, vertices, edges⟩

/-- The minimizer's core can be rooted at a leaf of largest endpoint mass.
At a deepest obstruction, every outward sector is a path of bridges.
In the obstruction-free case, the induced graph on the cuts is a path. -/
theorem minimizer_rooted_core_dichotomy {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : 3 ≤ cutCount G)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ r : actualCuts D,
      let root := coreCut D r.val r.property
      OneJoinedPathTrees.degree (coreGraph D) root = 1 ∧
      1 ≤ flowerMass D r.val ∧
      (∀ v : actualCuts D,
        OneJoinedPathTrees.degree (coreGraph D) (coreCut D v.val v.property) = 1 →
        flowerMass D v.val ≤ flowerMass D r.val) ∧
      (∀ v : actualCuts D, ∃ e : G.induce (D.flower v.val) ≃g gadget (flowerMass D v.val),
        e ⟨v.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D v.val)) ∧
      ((∀ x, ¬ badCoreNode D x) ∧
        (∃ e : SimpleGraph.pathGraph (cutCount G) ≃g G.induce (actualCuts D),
          EndpointFlowerCover D (e ⟨0, by omega⟩) (e ⟨cutCount G - 1, by omega⟩)) ∨
        ∃ b : D.coreNodes, badCoreNode D b ∧
          (∀ x, badCoreNode D x → (coreGraph D).dist root x ≤ (coreGraph D).dist root b) ∧
          ∀ c, (coreGraph D).Adj b c → (coreGraph D).dist root b < (coreGraph D).dist root c →
            CoreSectorPath D b c) := by
  classical
  obtain ⟨r, hr, hdeg, hmass, hleaf⟩ := largest_core_leaf D (by omega)
  let root := coreCut D r hr
  have hT := D.core_isTree hr
  refine ⟨⟨r, hr⟩, hdeg, hmass, fun v => hleaf v.val v.property, ?_, ?_⟩
  · intro v
    exact minimizer_flower_iso D hG hc hmin ((D.cut_iff _).mpr v.property)
  · let : Finite D.Index := D.finiteIndex
    let := Fintype.ofFinite D.coreNodes
    let bad := Finset.univ.filter (badCoreNode D)
    by_cases hbad : bad.Nonempty
    · obtain ⟨b, hb, hmax⟩ := bad.exists_max_image ((coreGraph D).dist root) hbad
      have hbmax x (hx : badCoreNode D x) : (coreGraph D).dist root x ≤
          (coreGraph D).dist root b :=
        hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      exact Or.inr ⟨b, (Finset.mem_filter.mp hb).2, hbmax,
        fun c hbc hout => deepest_core_sector D hT hbmax hbc hout⟩
    · have hgood x (hx : badCoreNode D x) : False :=
        hbad ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      obtain ⟨e⟩ := actualCut_path_of_no_bad D ⟨r, hr⟩ hgood
      exact Or.inl ⟨hgood, e, no_bad_endpoint_cover D hG (by omega) hgood e⟩

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
