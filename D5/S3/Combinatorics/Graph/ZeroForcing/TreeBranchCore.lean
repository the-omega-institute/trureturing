/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Pendant paths and branch cores of finite trees. -/

import D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree
import D5.S3.Combinatorics.Graph.LinearForests.TreePathCuts
import D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation
import D5.S3.Combinatorics.Graph.ZeroForcing.CrossingSmallestOrder
import D5.S3.Combinatorics.Graph.ZeroForcing.SpiderConnectedForcing
import Mathlib.Algebra.Polynomial.BigOperators
import OmegaBuild.Commands

/-! Pendant paths and branch cores of finite trees. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction

open SimpleGraph Finset Polynomial
open ConnectedForcingCrossingRefutation
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree
open private CrossingSmallestOrder.coefficient_iso
  from D5.S3.Combinatorics.Graph.ZeroForcing.CrossingSmallestOrder

/-- Deleting a vertex of an acyclic graph separates its distinct neighbours. -/
private theorem same_deleted_component_neighbors {V : Type*} {T : SimpleGraph V}
    (hT : T.IsAcyclic) {b x y : V} (hbx : T.Adj b x) (hby : T.Adj b y)
    (hxy : (T.induce ({b} : Set V)ᶜ).Reachable
      ⟨x, hbx.ne'⟩ ⟨y, hby.ne'⟩) : x = y := by
  obtain ⟨w, hw⟩ := hxy.exists_isPath
  let incl : (T.induce ({b} : Set V)ᶜ) →g T := ⟨Subtype.val, fun h => h⟩
  let q := w.map incl
  have hq : q.IsPath := hw.map Subtype.val_injective
  have hbq : b ∉ q.support := by
    simp only [q, Walk.support_map, List.mem_map]
    rintro ⟨u, _, hu⟩
    exact u.property (show u.val = b from hu)
  have hpath : (Walk.cons hbx q).IsPath := hq.cons hbq
  have hy : y ∈ (Walk.cons hbx q).support := (Walk.cons hbx q).end_mem_support
  simpa [Walk.snd_cons] using (hT.eq_snd_of_adj_start hpath hby hy).symm

/-- A branch vertex belongs to every connected zero forcing set in a tree. -/
theorem branch_mem_connected_forcing {V : Type*} {T : SimpleGraph V}
    (hT : T.IsAcyclic) {S : Finset V} (hS : connectedForcing T S)
    {b : V} (hdeg : ∃ x y z : T.neighborSet b, x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    b ∈ S := by
  classical
  by_contra hbs
  let C := ({b} : Set V)ᶜ
  have hincl : (S : Set V) ⊆ C := fun v hv he => hbs ((show v = b from he) ▸ hv)
  obtain ⟨seed⟩ := hS.1.nonempty
  let root : C := ⟨seed.val, hincl seed.property⟩
  let inComponent (v : V) : Prop := ∃ hv : v ∈ C, (T.induce C).Reachable root ⟨v, hv⟩
  have hstart (v : V) (hv : v ∈ S) : inComponent v :=
    ⟨hincl hv, (hS.1.preconnected seed ⟨v, hv⟩).map (T.induceHomOfLE hincl).toHom⟩
  have hstep {v w : V} (h : inComponent v) (hvw : T.Adj v w) (hw : w ≠ b) :
      inComponent w := by
    obtain ⟨hv, hr⟩ := h
    exact ⟨hw, hr.trans (show (T.induce C).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable⟩
  have hunique {x y : T.neighborSet b} (hx : inComponent x) (hy : inComponent y) : x = y := by
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    exact Subtype.ext (same_deleted_component_neighbors hT x.property y.property (hx.symm.trans hy))
  have houtside : ∃ x y : T.neighborSet b, x ≠ y ∧ ¬ inComponent x ∧ ¬ inComponent y := by
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hdeg
    by_cases hx : inComponent x
    · exact ⟨y, z, hyz, fun hy => hxy (hunique hx hy), fun hz => hxz (hunique hx hz)⟩
    by_cases hy : inComponent y
    · exact ⟨x, z, hxz, hx, fun hz => hyz (hunique hy hz)⟩
    exact ⟨x, y, hxy, hx, hy⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := houtside
  have hinvariant (v : V) (hv : Black T (S : Set V) v) : v = b ∨ inComponent v := by
    induction hv with
    | init hv => exact Or.inr (hstart _ hv)
    | @force u w hu huw hall ihu ihall =>
      by_cases hwb : w = b
      · exact Or.inl hwb
      right
      rcases ihu with rfl | hu'
      · exfalso
        have excluded (z : T.neighborSet u) (hz : ¬ inComponent z) (hzw : (z : V) ≠ w) : False :=
          (ihall z z.property hzw).elim z.property.ne' hz
        by_cases hxw : (x : V) = w
        · exact excluded y hy (fun hyw => hxy (Subtype.ext (hxw.trans hyw.symm)))
        · exact excluded x hx hxw
      · exact hstep hu' huw hwb
  exact (hinvariant x (hS.2 x)).elim x.property.ne' hx

private def Branch {V : Type*} (T : SimpleGraph V) (b : V) : Prop :=
  ∃ x y z : T.neighborSet b, x ≠ y ∧ x ≠ z ∧ y ≠ z

private def branchCore {V : Type*} (T : SimpleGraph V) : Set V :=
  {v | ∃ b c, Branch T b ∧ Branch T c ∧ ∃ q : T.Path b c, v ∈ q.val.support}

private theorem mem_branchCore {V : Type*} {T : SimpleGraph V} {b : V} (hb : Branch T b) :
    b ∈ branchCore T := ⟨b, b, hb, hb, ⟨Walk.nil, by simp⟩, by simp⟩

private theorem path_support_subset_of_induce_connected {V : Type*}
    {T : SimpleGraph V} (hT : T.IsAcyclic) {S : Set V}
    (hS : (T.induce S).Connected) {b c : V} (hb : b ∈ S) (hc : c ∈ S)
    (q : T.Path b c) : ∀ v ∈ q.val.support, v ∈ S := by
  obtain ⟨w, hw⟩ := hS.exists_isPath ⟨b, hb⟩ ⟨c, hc⟩
  let incl : T.induce S →g T := ⟨Subtype.val, fun h => h⟩
  have heq : q.val = w.map incl :=
    congrArg Subtype.val ((hT.subsingleton_path b c).elim q ⟨_, hw.map Subtype.val_injective⟩)
  intro v hv
  rw [heq, Walk.support_map, List.mem_map] at hv
  obtain ⟨x, _, hx⟩ := hv
  exact (show x.val = v from hx) ▸ x.property

/-- Connected zero forcing sets contain all vertices of the paths between branch vertices. -/
private theorem branchCore_subset_connected_forcing {V : Type*} {T : SimpleGraph V}
    (hT : T.IsAcyclic) {S : Finset V} (hS : connectedForcing T S) :
    branchCore T ⊆ (S : Set V) := by
  rintro v ⟨b, c, hb, hc, q, hv⟩
  exact path_support_subset_of_induce_connected hT hS.1
    (branch_mem_connected_forcing hT hS hb) (branch_mem_connected_forcing hT hS hc) q v hv


theorem leaf_iff_unique_neighbor {V : Type*} (T : SimpleGraph V) (v : V) :
    Nat.card (T.neighborSet v) = 1 ↔
      ∃ w, T.Adj v w ∧ ∀ u, T.Adj v u → u = w := by
  rw [Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨w, h⟩
    exact ⟨w.val, w.property, fun u hu => congrArg Subtype.val (h ⟨u, hu⟩)⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨⟨w, hw⟩, fun u => Subtype.ext (h u.val u.property)⟩

/-- The pendant paths of a branch core, indexed by their terminal leaves. -/
private structure PendantPaths {V : Type*} (T : SimpleGraph V) (p : ℕ) where
  length : Fin p → ℕ
  positive : ∀ j, 0 < length j
  vertex : (Σ j, Fin (length j)) ≃ {v : V // v ∉ branchCore T}
  path : ∀ j, ∀ i k : Fin (length j), i.val ≤ k.val →
    ∃ b ∈ branchCore T, ∃ q : T.Path b (vertex ⟨j, k⟩).val,
      (vertex ⟨j, i⟩).val ∈ q.val.support

open Classical in
/-- Prefix choices bound the total number of connected forcing sets. -/
private theorem forcing_count_le_prefix_product {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsAcyclic) {p : ℕ} (P : PendantPaths T p) :
    (univ.filter fun S : Finset V => connectedForcing T S).card ≤ ∏ j, (P.length j + 1) := by
  classical
  let occupied (S : Finset V) (j : Fin p) :=
    (univ : Finset (Fin (P.length j))).filter fun i => (P.vertex ⟨j, i⟩).val ∈ S
  let size (S : Finset V) (j : Fin p) := (occupied S j).card
  have hsize (S : Finset V) (j : Fin p) : size S j ≤ P.length j :=
    (card_filter_le _ _).trans (by simp)
  have hprefix (S : Finset V) (hS : connectedForcing T S) (j : Fin p)
      (i k : Fin (P.length j)) (hik : i.val ≤ k.val)
      (hk : k ∈ occupied S j) : i ∈ occupied S j := by
    have hkS : (P.vertex ⟨j, k⟩).val ∈ S := (mem_filter.mp hk).2
    obtain ⟨b, hb, q, hq⟩ := P.path j i k hik
    have hmem := path_support_subset_of_induce_connected hT hS.1
      (branchCore_subset_connected_forcing hT hS hb) (show _ ∈ (S : Set V) from hkS) q _ hq
    exact mem_filter.mpr ⟨mem_univ _, hmem⟩
  have htotal : (Fintype.piFinset fun j => range (P.length j + 1)).card =
      ∏ j, (P.length j + 1) := by simp
  rw [← htotal]
  refine card_le_card_of_injOn size ?_ ?_
  · intro S _
    exact Fintype.mem_piFinset.mpr (fun j => mem_range.mpr (Nat.lt_succ_of_le (hsize S j)))
  · intro S hS U hU heq
    have hS' := (mem_filter.mp hS).2
    have hU' := (mem_filter.mp hU).2
    have hOcc (j : Fin p) : occupied S j = occupied U j := by
      have hsubset : occupied S j ⊆ occupied U j ∨ occupied U j ⊆ occupied S j := by
        by_cases hle : occupied S j ⊆ occupied U j
        · exact Or.inl hle
        right
        obtain ⟨i, hiS, hiU⟩ := not_subset.mp hle
        intro k hkU
        have hki : k.val ≤ i.val := by
          by_contra! hlt
          exact hiU (hprefix U hU' j i k (le_of_lt hlt) hkU)
        exact hprefix S hS' j k i hki hiS
      have hcard : (occupied S j).card = (occupied U j).card := congrFun heq j
      rcases hsubset with h | h
      · exact eq_of_subset_of_card_le h hcard.ge
      · exact (eq_of_subset_of_card_le h hcard.le).symm
    ext v
    by_cases hv : v ∈ branchCore T
    · have hs := branchCore_subset_connected_forcing hT hS' hv
      have hu := branchCore_subset_connected_forcing hT hU' hv
      exact iff_of_true hs hu
    · obtain ⟨⟨j, i⟩, hi⟩ := P.vertex.surjective ⟨v, hv⟩
      have hv' : (P.vertex ⟨j, i⟩).val = v := congrArg Subtype.val hi
      rw [← hv']
      simpa [occupied] using Finset.ext_iff.mp (hOcc j) i

open scoped Sym2

/-- The hull of the branching vertices is already the union of the paths
from any one branching vertex to all the others. -/
private theorem branchCore_connected {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {b : V} (hb : Branch T b) : (T.induce (branchCore T)).Connected := by
  let radial : Set V :=
    {v | ∃ c, Branch T c ∧ ∃ q : T.Path b c, v ∈ q.val.support}
  let root : radial := ⟨b, b, hb, ⟨Walk.nil, Walk.IsPath.nil⟩, by simp⟩
  have hr (v : radial) : (T.induce radial).Reachable root v := by
    classical
    obtain ⟨c, hc, q, hv⟩ := v.property
    have ha : ∀ w ∈ q.val.support, w ∈ radial := fun w hw => ⟨c, hc, q, hw⟩
    let w := q.val.takeUntil v.val hv
    have hw : ∀ x ∈ w.support, x ∈ radial := fun x hx =>
      ha x (Walk.support_takeUntil_subset_support _ _ hx)
    exact ⟨w.induce radial hw⟩
  have hconn : (T.induce radial).Connected :=
    SimpleGraph.connected_iff_exists_forall_reachable (G := T.induce radial) |>.mpr ⟨root, hr⟩
  have heq : radial = branchCore T := by
    apply Set.Subset.antisymm
    · rintro v ⟨c, hc, q, hv⟩
      exact ⟨b, c, hb, hc, q, hv⟩
    rintro v ⟨x, y, hx, hy, q, hv⟩
    have hbr (w : V) (hw : Branch T w) : w ∈ radial := by
      obtain ⟨t, ht⟩ := hT.connected.exists_isPath b w
      exact ⟨w, hw, ⟨t, ht⟩, t.end_mem_support⟩
    exact path_support_subset_of_induce_connected hT.isAcyclic hconn
      (hbr x hx) (hbr y hy) q v hv
  exact heq ▸ hconn

private def crossingGraph {V : Type*} (K : Set V) : SimpleGraph V where
  Adj u v := (u ∈ K ∧ v ∉ K) ∨ (v ∈ K ∧ u ∉ K)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)

private theorem walk_find_boundary {V : Type*} {T : SimpleGraph V} (K : Set V)
    {x r : V} (w : T.Walk x r) (hx : x ∉ K) (hr : r ∈ K) :
    ∃ u v, u ∉ K ∧ v ∈ K ∧ T.Adj u v ∧
      OneJoinedPathTrees.component T (crossingGraph K).edgeSet x =
        OneJoinedPathTrees.component T (crossingGraph K).edgeSet u := by
  induction w with
  | nil => exact (hx hr).elim
  | @cons a b r hab w ih =>
    by_cases hb : b ∈ K
    · exact ⟨a, b, hx, hb, hab, rfl⟩
    obtain ⟨u, v, hu, hv, huv, hcomp⟩ := ih hb hr
    have hn : s(a, b) ∉ (crossingGraph K).edgeSet := by
      intro he
      have hc : (a ∈ K ∧ b ∉ K) ∨ (b ∈ K ∧ a ∉ K) := he
      exact hc.elim (fun h => hx h.1) (fun h => hb h.1)
    exact ⟨u, v, hu, hv, huv,
      (OneJoinedPathTrees.same_component_of_uncut hab hn).trans hcomp⟩

/-- Each residual component outside a connected core attaches at one edge. -/
private theorem exists_unique_boundary {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {K : Set V} (hK : (T.induce K).Connected) {x : V} (hx : x ∉ K) :
    ∃! uv : V × V, uv.1 ∉ K ∧ uv.2 ∈ K ∧ T.Adj uv.1 uv.2 ∧
      OneJoinedPathTrees.component T (crossingGraph K).edgeSet x =
        OneJoinedPathTrees.component T (crossingGraph K).edgeSet uv.1 := by
  obtain ⟨⟨r, hr⟩⟩ := hK.nonempty
  obtain ⟨w⟩ := hT.connected x r
  obtain ⟨u, v, hu, hv, huv, hcomp⟩ := walk_find_boundary K w hx hr
  refine ⟨(u, v), ⟨hu, hv, huv, hcomp⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv', huv', hcomp'⟩
  let incl : T.induce K →g T.deleteEdges (crossingGraph K).edgeSet :=
    ⟨Subtype.val, by
      intro a b h
      refine deleteEdges_adj.mpr ⟨h, ?_⟩
      intro hcross
      have hc : (a.val ∈ K ∧ b.val ∉ K) ∨ (b.val ∈ K ∧ a.val ∉ K) := hcross
      exact hc.elim (fun h => h.2 b.property) (fun h => h.2 a.property)⟩
  have hsame : OneJoinedPathTrees.component T (crossingGraph K).edgeSet v =
      OneJoinedPathTrees.component T (crossingGraph K).edgeSet v' :=
    ConnectedComponent.sound ((hK ⟨v, hv⟩ ⟨v', hv'⟩).map incl)
  have hcut : s(u, v) ∈ (crossingGraph K).edgeSet := Or.inr ⟨hv, hu⟩
  exact Prod.ext_iff.mpr ((OneJoinedPathTrees.cutEndpoints_unique hT.isAcyclic
    huv hcut huv' (hcomp.symm.trans hcomp') hsame).imp Eq.symm Eq.symm)

private abbrev residual {V : Type*} (T : SimpleGraph V) (K : Set V) :=
  T.deleteEdges (crossingGraph K).edgeSet

private abbrev OutsideComponent {V : Type*} (T : SimpleGraph V) (K : Set V) :=
  {C : (residual T K).ConnectedComponent // ∀ x ∈ C.supp, x ∉ K}

private theorem residual_walk_mem {V : Type*} {T : SimpleGraph V} {K : Set V}
    {u v : V} (w : (residual T K).Walk u v) : u ∈ K ↔ v ∈ K := by
  induction w with
  | nil => rfl
  | @cons a b c h _ ih =>
    have hn := (deleteEdges_adj.mp h).2
    have he : a ∈ K ↔ b ∈ K := by
      constructor
      · intro ha
        by_contra hb
        exact hn (Or.inl ⟨ha, hb⟩)
      · intro hb
        by_contra ha
        exact hn (Or.inr ⟨hb, ha⟩)
    exact he.trans ih

private theorem outside_of_mem_component {V : Type*} {T : SimpleGraph V} {K : Set V}
    {C : (residual T K).ConnectedComponent} {u v : V} (hu : u ∈ C.supp) (hv : v ∈ C.supp)
    (huK : u ∉ K) : v ∉ K := by
  obtain ⟨w⟩ := C.reachable_of_mem_supp hu hv
  exact huK ∘ (residual_walk_mem w).mpr

private theorem core_vertex_not_leaf {V : Type*} {T : SimpleGraph V}
    {v : V} (hv : v ∈ branchCore T) : Nat.card (T.neighborSet v) ≠ 1 := by
  rintro hleaf
  obtain ⟨b, c, hb, hc, q, hq⟩ := hv
  obtain ⟨w, _, hw⟩ := (leaf_iff_unique_neighbor T v).mp hleaf
  have hnot (ha : Branch T v) : False := by
    obtain ⟨x, y, _, hxy, _, _⟩ := ha
    exact hxy (Subtype.ext ((hw x x.property).trans (hw y y.property).symm))
  obtain ⟨j, hj, hlt⟩ := Walk.mem_support_iff_exists_getVert.mp hq
  by_cases hzero : j = 0
  · subst j
    simp only [Walk.getVert_zero] at hj
    exact hnot (hj ▸ hb)
  by_cases hend : j = q.val.length
  · subst j
    rw [Walk.getVert_length] at hj
    exact hnot (hj ▸ hc)
  have hbefore : j - 1 + 1 = j := by omega
  have he₀ : T.Adj v (q.val.getVert (j - 1)) := by
    rw [← hj, ← hbefore]
    exact (q.val.adj_getVert_succ (i := j - 1) (by omega)).symm
  have he₁ : T.Adj v (q.val.getVert (j + 1)) := by
    rw [← hj]
    exact q.val.adj_getVert_succ (i := j) (by omega)
  have he := (hw _ he₀).trans (hw _ he₁).symm
  have hli : j - 1 ∈ {i | i ≤ q.val.length} := by
    change j - 1 ≤ q.val.length
    omega
  have hri : j + 1 ∈ {i | i ≤ q.val.length} := by
    change j + 1 ≤ q.val.length
    omega
  have hidx := q.property.getVert_injOn hli hri he
  omega

private abbrev BranchLeg {V : Type*} (T : SimpleGraph V) :=
  OutsideComponent T (branchCore T)

private noncomputable def outsideComponentOf {V : Type*} {T : SimpleGraph V} {K : Set V}
    (x : V) (hx : x ∉ K) : OutsideComponent T K :=
  ⟨(residual T K).connectedComponentMk x, fun _ hv => outside_of_mem_component
    ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) hv hx⟩

private theorem outside_path {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsAcyclic)
    (C : BranchLeg T) : ∃ m, Nonempty (pathGraph (m + 1) ≃g C.val.toSimpleGraph) := by
  apply OneJoinedPathTrees.path_of_degree_le_two
    ⟨C.val.connected_toSimpleGraph, (hT.anti (deleteEdges_le _)).induce _⟩
  intro x
  by_contra! h
  classical
  let := Fintype.ofFinite (C.val.toSimpleGraph.neighborSet x)
  change 2 < (C.val.toSimpleGraph.neighborSet x).ncard at h
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp h
  let lift (y : C.val.toSimpleGraph.neighborSet x) : T.neighborSet x.val :=
    ⟨y.val.val, (deleteEdges_adj.mp y.property).1⟩
  have hinj : Function.Injective lift := by
    intro y z he
    have hh : (lift y).val = (lift z).val := congrArg Subtype.val he
    have hval : y.val.val = z.val.val := by simpa only [lift] using hh
    exact Subtype.ext (Subtype.ext hval)
  exact C.property x x.property (mem_branchCore
    ⟨lift a, lift b, lift c, (fun he => hab (hinj he)), (fun he => hac (hinj he)),
      (fun he => hbc (hinj he))⟩)

private def reverse_path (m : ℕ) : pathGraph m ≃g pathGraph m where
  toEquiv := Fin.revPerm
  map_rel_iff' {i j} := by
    change (pathGraph m).Adj i.rev j.rev ↔ (pathGraph m).Adj i j
    rw [pathGraph_adj, pathGraph_adj, Fin.val_rev, Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega

private structure OrderedLeg {V : Type*} {T : SimpleGraph V} (C : BranchLeg T) where
  lengthMinusOne : ℕ
  label : pathGraph (lengthMinusOne + 1) ≃g C.val.toSimpleGraph
  root : V
  root_mem : root ∈ branchCore T
  attaches : T.Adj (label 0).val root
  unique_attach : ∀ (u : C.val.supp) v, v ∈ branchCore T → T.Adj u.val v →
    u = label 0 ∧ v = root

private theorem orderedLeg_exists {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcore : (T.induce (branchCore T)).Connected) (C : BranchLeg T) :
    Nonempty (OrderedLeg C) := by
  classical
  obtain ⟨x, hx⟩ := C.val.nonempty_supp
  obtain ⟨⟨port, root⟩, ⟨hpout, hr, hpr, hxport⟩, huniq⟩ :=
    exists_unique_boundary hT hcore (C.property x hx)
  have hp : port ∈ C.val.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    exact hxport.symm.trans hx
  let a : C.val.supp := ⟨port, hp⟩
  obtain ⟨m, ⟨e⟩⟩ := outside_path hT.isAcyclic C
  let i := e.symm a
  have hpos : i.val = 0 ∨ i.val = m := by
    by_contra! hi
    let lo : Fin (m + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    let up : Fin (m + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
    have ea : e i = a := e.apply_symm_apply a
    have hpa (k : Fin (m + 1)) (hk : (pathGraph (m + 1)).Adj i k) :
        T.Adj port (e k).val := by
      have he := e.map_adj_iff.mpr hk
      rw [ea] at he
      exact (deleteEdges_adj.mp he).1
    have hlo : T.Adj port (e lo).val := hpa lo (pathGraph_adj.mpr (Or.inr (by
      dsimp [lo]
      omega)))
    have hup : T.Adj port (e up).val := hpa up (pathGraph_adj.mpr (Or.inl rfl))
    have hne : (e lo).val ≠ (e up).val := by
      intro he
      have hh := congrArg Fin.val (e.injective (Subtype.ext he))
      dsimp [lo, up] at hh
      omega
    have hn (z : C.val.supp) : root ≠ z.val := by
      intro hz
      exact C.property _ z.property (hz ▸ hr)
    have hbranch : Branch T port := ⟨⟨root, hpr⟩, ⟨(e lo).val, hlo⟩, ⟨(e up).val, hup⟩,
      fun h => hn (e lo) (congrArg Subtype.val h),
      fun h => hn (e up) (congrArg Subtype.val h),
      fun h => hne (congrArg (fun x : T.neighborSet port => x.val) h)⟩
    exact hpout (mem_branchCore hbranch)
  have hchoose : ∃ f : pathGraph (m + 1) ≃g C.val.toSimpleGraph, f 0 = a := by
    rcases hpos with h0 | hm
    · refine ⟨e, ?_⟩
      rw [show (0 : Fin (m + 1)) = i from Fin.ext h0.symm, e.apply_symm_apply]
    · refine ⟨(reverse_path (m + 1)).trans e, ?_⟩
      change e ((0 : Fin (m + 1)).rev) = a
      rw [show (0 : Fin (m + 1)).rev = i from Fin.ext (by rw [Fin.val_rev]; simp; omega),
        e.apply_symm_apply]
  obtain ⟨f, hf⟩ := hchoose
  refine ⟨⟨m, f, root, hr, by rw [hf]; exact hpr, ?_⟩⟩
  intro u v hv huv
  have hu := C.property u.val u.property
  have hcmp : OneJoinedPathTrees.component T (crossingGraph (branchCore T)).edgeSet x =
      OneJoinedPathTrees.component T (crossingGraph (branchCore T)).edgeSet u.val := by
    have hx' := (ConnectedComponent.mem_supp_iff _ _).mp hx
    have hu' := (ConnectedComponent.mem_supp_iff _ _).mp u.property
    exact hx'.trans hu'.symm
  have he := huniq (u.val, v) ⟨hu, hv, huv, hcmp⟩
  exact ⟨Subtype.ext ((congrArg Prod.fst he).trans (congrArg Subtype.val hf).symm),
    congrArg Prod.snd he⟩

private theorem adjacent_of_same_leg {V : Type*} {T : SimpleGraph V} {C : BranchLeg T}
    (L : OrderedLeg C) {u v : Fin (L.lengthMinusOne + 1)} :
    T.Adj (L.label u).val (L.label v).val ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  rw [← pathGraph_adj, ← L.label.map_adj_iff]
  change _ ↔ (residual T (branchCore T)).Adj (L.label u).val (L.label v).val
  rw [deleteEdges_adj]
  exact ⟨fun h => ⟨h, fun hcross => hcross.elim
    (fun h' => C.property _ (L.label u).property h'.1)
    (fun h' => C.property _ (L.label v).property h'.1)⟩, And.left⟩

private theorem outside_edge_stays_component {V : Type*} {T : SimpleGraph V}
    {x y : V} (hx : x ∉ branchCore T) (hy : y ∉ branchCore T) (he : T.Adj x y) :
    (residual T (branchCore T)).connectedComponentMk x =
      (residual T (branchCore T)).connectedComponentMk y :=
  OneJoinedPathTrees.same_component_of_uncut he (fun hc => hc.elim
    (fun h => hx h.1) (fun h => hy h.1))

private theorem leg_leaf_iff_last {V : Type*} {T : SimpleGraph V} {C : BranchLeg T}
    (L : OrderedLeg C) (i : Fin (L.lengthMinusOne + 1)) :
    Nat.card (T.neighborSet (L.label i).val) = 1 ↔ i.val = L.lengthMinusOne := by
  rw [leaf_iff_unique_neighbor]
  have hnext (hlt : i.val < L.lengthMinusOne) :
      ∃ v, T.Adj (L.label i).val v ∧ v ≠ L.root ∧ v ∈ C.val.supp := by
    let k : Fin (L.lengthMinusOne + 1) := ⟨i.val + 1, by omega⟩
    refine ⟨(L.label k).val, (adjacent_of_same_leg L).mpr (Or.inl rfl), ?_, (L.label k).property⟩
    exact fun he => C.property _ (L.label k).property (he.symm ▸ L.root_mem)
  have hprev (h0 : 0 < i.val) :
      T.Adj (L.label i).val (L.label ⟨i.val - 1, by have := i.isLt; omega⟩).val :=
    (adjacent_of_same_leg L).mpr (Or.inr (by simp; omega))
  constructor
  · rintro ⟨v, _, hv⟩
    by_contra hn
    have hlt : i.val < L.lengthMinusOne := by have := i.isLt; omega
    obtain ⟨w, hw, hwr, _⟩ := hnext hlt
    by_cases h0 : i.val = 0
    · have he : i = 0 := Fin.ext h0
      have hroot : T.Adj (L.label i).val L.root := he.symm ▸ L.attaches
      exact hwr ((hv w hw).trans (hv L.root hroot).symm)
    let previous : Fin (L.lengthMinusOne + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hwEq : (L.label previous).val = w := (hv _ (hprev (by omega))).trans (hv _ hw).symm
    -- The witness supplied by the next index is distinct from the previous index.
    have hwNext : w = (L.label ⟨i.val + 1, by omega⟩).val := by
      apply hv _ hw |>.trans
      exact (hv _ ((adjacent_of_same_leg L).mpr (Or.inl rfl))).symm
    have hinj := congrArg Fin.val (L.label.injective
      (Subtype.ext (hwEq.trans hwNext)))
    change i.val - 1 = i.val + 1 at hinj
    omega
  · intro hi
    by_cases h0 : i.val = 0
    · have he : i = 0 := Fin.ext h0
      refine ⟨L.root, he.symm ▸ L.attaches, fun w hw => ?_⟩
      by_cases hK : w ∈ branchCore T
      · exact (L.unique_attach _ _ hK hw).2
      have hc := outside_edge_stays_component (C.property _ (L.label i).property) hK hw
      have hwC : w ∈ C.val.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
        (hc.symm.trans ((ConnectedComponent.mem_supp_iff _ _).mp (L.label i).property))
      let j := L.label.symm ⟨w, hwC⟩
      have hj0 : j.val = 0 := by have := j.isLt; omega
      have hj : L.label j = ⟨w, hwC⟩ := L.label.apply_symm_apply _
      have hstep := (adjacent_of_same_leg L).mp (show T.Adj (L.label i).val (L.label j).val by
        rw [hj]; exact hw)
      omega
    · let k : Fin (L.lengthMinusOne + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      refine ⟨(L.label k).val, hprev (by omega), fun w hw => ?_⟩
      by_cases hK : w ∈ branchCore T
      · have he := L.label.injective (L.unique_attach _ _ hK hw).1
        exact (h0 (congrArg Fin.val he)).elim
      have hc := outside_edge_stays_component (C.property _ (L.label i).property) hK hw
      have hwC : w ∈ C.val.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
        (hc.symm.trans ((ConnectedComponent.mem_supp_iff _ _).mp (L.label i).property))
      let j := L.label.symm ⟨w, hwC⟩
      have hj : L.label j = ⟨w, hwC⟩ := L.label.apply_symm_apply _
      have hstep := (adjacent_of_same_leg L).mp (show T.Adj (L.label i).val (L.label j).val by
        rw [hj]; exact hw)
      have hji : j = k := Fin.ext (by have := j.isLt; dsimp [k]; omega)
      exact (congrArg Subtype.val hj).symm.trans (congrArg (fun t => (L.label t).val) hji)

private theorem orderedLeg_prefix {V : Type*} {T : SimpleGraph V} {C : BranchLeg T}
    (L : OrderedLeg C) (i k : Fin (L.lengthMinusOne + 1)) (hik : i.val ≤ k.val) :
    ∃ q : T.Path L.root (L.label k).val, (L.label i).val ∈ q.val.support := by
  have aux (m : ℕ) : ∀ hm : m < L.lengthMinusOne + 1,
      ∃ q : T.Path L.root (L.label ⟨m, hm⟩).val,
        ∀ v, v ∈ q.val.support ↔ v = L.root ∨
          ∃ u : Fin (L.lengthMinusOne + 1), u.val ≤ m ∧ (L.label u).val = v := by
    induction m with
    | zero =>
      intro hm
      have hr : L.root ∉ ((Walk.nil : T.Walk (L.label 0).val (L.label 0).val)).support := by
        simp
        intro he
        exact C.property _ (L.label 0).property (he ▸ L.root_mem)
      refine ⟨⟨Walk.cons L.attaches.symm Walk.nil, Walk.IsPath.nil.cons hr⟩, ?_⟩
      intro v
      change v ∈ [L.root, (L.label 0).val] ↔
        v = L.root ∨ ∃ u : Fin (L.lengthMinusOne + 1), u.val ≤ 0 ∧ (L.label u).val = v
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      apply or_congr_right
      constructor
      · intro hv
        exact ⟨0, le_rfl, hv.symm⟩
      · rintro ⟨u, hu, he⟩
        have hu0 : u = 0 := Fin.ext (Nat.eq_zero_of_le_zero hu)
        simpa only [hu0] using he.symm
    | succ m ih =>
      intro hm
      have hprev : m < L.lengthMinusOne + 1 := by omega
      obtain ⟨q, hq⟩ := ih hprev
      let j : Fin (L.lengthMinusOne + 1) := ⟨m + 1, hm⟩
      have he : T.Adj (L.label ⟨m, hprev⟩).val (L.label j).val :=
        (adjacent_of_same_leg L).mpr (Or.inl rfl)
      have hn : (L.label j).val ∉ q.val.support := by
        intro hmem
        rcases (hq _).mp hmem with hroot | ⟨u, hu, heq⟩
        · exact C.property _ (L.label j).property (hroot.symm ▸ L.root_mem)
        have hidx := congrArg Fin.val (L.label.injective (Subtype.ext heq))
        change u.val = m + 1 at hidx
        omega
      refine ⟨⟨q.val.concat he, q.property.concat hn he⟩, ?_⟩
      intro v
      rw [Walk.support_concat, List.mem_append, List.mem_singleton, hq]
      constructor
      · rintro ((hr | ⟨u, hu, heq⟩) | hj)
        · exact Or.inl hr
        · exact Or.inr ⟨u, by omega, heq⟩
        · exact Or.inr ⟨j, le_rfl, hj.symm⟩
      · rintro (hr | ⟨u, hu, heq⟩)
        · exact Or.inl (Or.inl hr)
        by_cases hum : u.val ≤ m
        · exact Or.inl (Or.inr ⟨u, hum, heq⟩)
        have huj : u = j := Fin.ext (by dsimp [j]; omega)
        right
        change v = (L.label j).val
        simpa only [huj] using heq.symm
  obtain ⟨q, hq⟩ := aux k.val k.isLt
  exact ⟨q, (hq _).mpr (Or.inr ⟨i, hik, rfl⟩)⟩

private abbrev Leaf {V : Type*} (T : SimpleGraph V) :=
  {v : V // Nat.card (T.neighborSet v) = 1}

private theorem component_eq_of_common_vertex {V : Type*} {T : SimpleGraph V}
    {C D : BranchLeg T} {v : V} (hc : v ∈ C.val.supp) (hd : v ∈ D.val.supp) : C = D :=
  Subtype.ext (((ConnectedComponent.mem_supp_iff _ _).mp hc).symm.trans
    ((ConnectedComponent.mem_supp_iff _ _).mp hd))

private structure TreeLayout {V : Type*} (T : SimpleGraph V) (p : ℕ)
    extends PendantPaths T p where
  hub : Fin p → {v : V // v ∈ branchCore T}
  leg_adj : ∀ (j k : Fin p) (i : Fin (length j)) (t : Fin (length k)),
    T.Adj (vertex ⟨j, i⟩).val (vertex ⟨k, t⟩).val ↔
      j = k ∧ (i.val + 1 = t.val ∨ t.val + 1 = i.val)
  core_adj : ∀ (j : Fin p) (i : Fin (length j)) (c : {v : V // v ∈ branchCore T}),
    T.Adj (vertex ⟨j, i⟩).val c.val ↔ i.val = 0 ∧ c = hub j

private theorem treeLayout_exists {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {p : ℕ} (hp : leafCount T = p) {b : V} (hb : Branch T b) :
    Nonempty (TreeLayout T p) := by
  classical
  let O (C : BranchLeg T) : OrderedLeg C :=
    (orderedLeg_exists hT (branchCore_connected hT hb) C).some
  let f (C : BranchLeg T) : Leaf T :=
    ⟨(O C |>.label (Fin.last (O C).lengthMinusOne)).val,
      (leg_leaf_iff_last (O C) (Fin.last _)).mpr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro C D he
      have heq : (f C).val = (f D).val := congrArg Subtype.val he
      exact component_eq_of_common_vertex ((O C).label _).property
        (heq.symm ▸ ((O D).label _).property)
    · intro v
      have hv : v.val ∉ branchCore T := fun hc => core_vertex_not_leaf hc v.property
      let C := outsideComponentOf (T := T) v.val hv
      have hvC : v.val ∈ C.val.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      let i := (O C).label.symm ⟨v.val, hvC⟩
      have he : (O C).label i = ⟨v.val, hvC⟩ := (O C).label.apply_symm_apply _
      have hi : i = Fin.last _ := Fin.ext ((leg_leaf_iff_last (O C) i).mp
        (show Nat.card (T.neighborSet ((O C).label i).val) = 1 by rw [he]; exact v.property))
      rw [hi] at he
      refine ⟨C, Subtype.ext ?_⟩
      change ((O C).label (Fin.last _)).val = v.val
      exact congrArg Subtype.val he
  let := Fintype.ofFinite (BranchLeg T)
  have hcount : Fintype.card (BranchLeg T) = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective f hf)]
    exact hp
  let ec := (Fintype.equivFinOfCardEq hcount).symm
  let L (j : Fin p) := O (ec j)
  let length (j : Fin p) := (L j).lengthMinusOne + 1
  let vert (x : Σ j, Fin (length j)) : {v : V // v ∉ branchCore T} :=
    ⟨((L x.1).label x.2).val, (ec x.1).property _ ((L x.1).label x.2).property⟩
  have hv : Function.Bijective vert := by
    constructor
    · rintro ⟨j, i⟩ ⟨k, t⟩ he
      have he' : ((L j).label i).val = ((L k).label t).val := congrArg Subtype.val he
      have hjk : j = k := ec.injective (component_eq_of_common_vertex
        ((L j).label i).property (he'.symm ▸ ((L k).label t).property))
      subst k
      exact congrArg (Sigma.mk j) ((L j).label.injective (Subtype.ext he'))
    · intro v
      let C := outsideComponentOf (T := T) v.val v.property
      let j := ec.symm C
      have hc : ec j = C := ec.apply_symm_apply C
      have hvC : v.val ∈ (ec j).val.supp := by
        rw [hc]
        exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      let i := (L j).label.symm ⟨v.val, hvC⟩
      refine ⟨⟨j, i⟩, Subtype.ext ?_⟩
      change ((L j).label i).val = v.val
      exact congrArg Subtype.val ((L j).label.apply_symm_apply ⟨v.val, hvC⟩)
  refine ⟨⟨⟨length, fun j => Nat.succ_pos _, Equiv.ofBijective vert hv, ?_⟩,
    fun j => ⟨(L j).root, (L j).root_mem⟩, ?_, ?_⟩⟩
  · intro j i k hik
    obtain ⟨q, hq⟩ := orderedLeg_prefix (L j) i k hik
    exact ⟨(L j).root, (L j).root_mem, q, hq⟩
  · intro j k i t
    change T.Adj ((L j).label i).val ((L k).label t).val ↔
      j = k ∧ (i.val + 1 = t.val ∨ t.val + 1 = i.val)
    by_cases h : j = k
    · subst k
      simp only [true_and]
      exact adjacent_of_same_leg (L j)
    constructor
    · intro he
      have hc := outside_edge_stays_component (vert ⟨j, i⟩).property (vert ⟨k, t⟩).property he
      have h' : (ec j).val = (ec k).val :=
        (((ConnectedComponent.mem_supp_iff _ _).mp ((L j).label i).property).symm.trans hc).trans
          ((ConnectedComponent.mem_supp_iff _ _).mp ((L k).label t).property)
      exact (h (ec.injective (Subtype.ext h'))).elim
    · exact fun he => (h he.1).elim
  · intro j i c
    change T.Adj ((L j).label i).val c.val ↔ i.val = 0 ∧
      c = ⟨(L j).root, (L j).root_mem⟩
    constructor
    · intro hadj
      obtain ⟨hi, hc⟩ := (L j).unique_attach _ _ c.property hadj
      exact ⟨congrArg Fin.val ((L j).label.injective hi), Subtype.ext hc⟩
    · rintro ⟨hi, rfl⟩
      have he : i = 0 := Fin.ext hi
      simpa only [he] using (L j).attaches

private theorem no_branch_leafCount_le_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (h : ∀ v, ¬ Branch T v) : leafCount T ≤ 2 := by
  classical
  have hd (v : V) : OneJoinedPathTrees.degree T v ≤ 2 := by
    by_contra! hd
    let := Fintype.ofFinite (T.neighborSet v)
    change 2 < (T.neighborSet v).ncard at hd
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hd
    exact h v (Fintype.two_lt_card_iff.mp hd)
  obtain ⟨m, ⟨e⟩⟩ := OneJoinedPathTrees.path_of_degree_le_two hT hd
  have hb (v : Leaf T) : (e.symm v.val).val = 0 ∨ (e.symm v.val).val = m := by
    let j := e.symm v.val
    change j.val = 0 ∨ j.val = m
    by_contra! hj
    let i : Fin (m + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    let k : Fin (m + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
    have hi : (pathGraph (m + 1)).Adj j i := pathGraph_adj.mpr (Or.inr (by dsimp [i]; omega))
    have hk : (pathGraph (m + 1)).Adj j k := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨u, _, hu⟩ := (leaf_iff_unique_neighbor T _).mp v.property
    have hi' := e.map_adj_iff.mpr hi
    have hk' := e.map_adj_iff.mpr hk
    rw [show e j = v.val from e.apply_symm_apply _] at hi' hk'
    have he := congrArg Fin.val (e.injective ((hu _ hi').trans (hu _ hk').symm))
    dsimp [i, k] at he
    omega
  let f (v : Leaf T) : Bool := decide ((e.symm v.val).val = 0)
  change Nat.card (Leaf T) ≤ 2
  have hc : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [← hc]
  apply Nat.card_le_card_of_injective f
  intro v w hvw
  apply Subtype.ext
  apply e.symm.injective
  apply Fin.ext
  have he : ((e.symm v.val).val = 0) ↔ (e.symm w.val).val = 0 := by
    simpa [f, decide_eq_decide] using hvw
  rcases hb v with h0 | hm
  · exact h0.trans (he.mp h0).symm
  rcases hb w with h0 | hw
  · exact (he.mpr h0).trans h0.symm
  · exact hm.trans hw.symm

private theorem layout_length_sum {V : Type*} [Fintype V] {T : SimpleGraph V} {p : ℕ}
    (P : PendantPaths T p) :
    (∑ j, P.length j) + Nat.card (branchCore T) = Fintype.card V := by
  classical
  have h := Nat.card_congr P.vertex
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  rw [h]
  have htotal := Set.ncard_add_ncard_compl (branchCore T)
  rw [Nat.card_eq_fintype_card] at htotal
  exact add_comm _ _ |>.trans htotal

private theorem spider_iso_of_singleton_core {V : Type*} {T : SimpleGraph V} {p : ℕ}
    (L : TreeLayout T p) (b : branchCore T) (hs : ∀ c : branchCore T, c = b) :
    Nonempty (SpiderConnectedForcing.spider L.length ≃g T) := by
  classical
  let f : SpiderConnectedForcing.V L.length → V
    | none => b.val
    | some x => (L.vertex x).val
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | u) (_ | v) h
      · rfl
      · change b.val = (L.vertex v).val at h
        exact ((L.vertex v).property (h ▸ b.property)).elim
      · change (L.vertex u).val = b.val at h
        exact ((L.vertex u).property (h.symm ▸ b.property)).elim
      · exact congrArg some (L.vertex.injective (Subtype.ext h))
    · intro v
      by_cases hv : v ∈ branchCore T
      · exact ⟨none, (congrArg Subtype.val (hs ⟨v, hv⟩)).symm⟩
      obtain ⟨x, hx⟩ := L.vertex.surjective ⟨v, hv⟩
      exact ⟨some x, congrArg Subtype.val hx⟩
  refine ⟨⟨Equiv.ofBijective f hf, ?_⟩⟩
  rintro (_ | ⟨j, i⟩) (_ | ⟨k, t⟩)
  · exact iff_of_false (T.loopless.irrefl b.val) id
  · change T.Adj b.val (L.vertex ⟨k, t⟩).val ↔ t.val = 0
    rw [adj_comm, L.core_adj, hs (L.hub k)]
    simp
  · change T.Adj (L.vertex ⟨j, i⟩).val b.val ↔ i.val = 0
    rw [L.core_adj, hs (L.hub j)]
    simp
  · exact L.leg_adj j k i t

private theorem spider_coefficient_at_leaves {p : ℕ} (h : Fin p → ℕ)
    (hp : 3 ≤ p) (hpos : ∀ j, 0 < h j) :
    coefficient (SpiderConnectedForcing.spider h) p = p := by
  rw [SpiderConnectedForcing.result hp hpos, coeff_X_pow_mul', Nat.sub_self,
    ite_eq_left (show p ≤ p from le_rfl), coeff_add, coeff_X_mul_zero, zero_add, finsetSum_coeff]
  have hgeom (t : Fin p) :
      (∑ e ∈ Finset.range (h t), (X : ℕ[X]) ^ e).coeff 0 = 1 := by
    rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro e _ he
      simp [coeff_X_pow, Ne.symm he]
    · intro hzero
      exact (hzero (Finset.mem_range.mpr (hpos t))).elim
  simp [coeff_zero_prod, hgeom]

open Classical in
/-- A finite tree with at least three leaves either has the spider's degree-p
coefficient or its total is bounded by the prefix product of a larger core. -/
theorem tree_coefficient_or_prefix_bound {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {p n : ℕ} (hp : 3 ≤ p) (hV : Fintype.card V = n) (hleaf : leafCount T = p) :
    coefficient T p = p ∨
      ∃ a : Fin p → ℕ, (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ n + p - 2 ∧
        (univ.filter fun S : Finset V => connectedForcing T S).card ≤ ∏ i, a i := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, Branch T b := by
    by_contra! h
    have := no_branch_leafCount_le_two hT h
    omega
  let b₀ : branchCore T := ⟨b, mem_branchCore hb⟩
  obtain ⟨L⟩ := treeLayout_exists hT hleaf hb
  by_cases hs : ∀ c : branchCore T, c = b₀
  · left
    obtain ⟨e⟩ := spider_iso_of_singleton_core L b₀ hs
    rw [← CrossingSmallestOrder.coefficient_iso _ _ e,
      spider_coefficient_at_leaves L.length hp L.positive]
  right
  obtain ⟨c₀, hc⟩ := not_forall.mp hs
  have htwo : 2 ≤ Nat.card (branchCore T) := by
    let := Fintype.ofFinite (branchCore T)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨c₀, b₀, hc⟩⟩
  have hlen := layout_length_sum L.toPendantPaths
  refine ⟨fun j => L.length j + 1, fun _ => Nat.succ_pos _, ?_,
    forcing_count_le_prefix_product hT.isAcyclic L.toPendantPaths⟩
  rw [sum_add_distrib]
  simp
  omega

end D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
