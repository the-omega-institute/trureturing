/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Deleting the unique cycle gives rooted trees and preserves the native cycle order. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import D5.S3.Combinatorics.Graph.ZeroForcing.CycleConnectedForcing
import D5.S3.Combinatorics.Graph.ZeroForcing.ContingentThreshold

namespace D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic

section

/-! ### Deleting the cycle edges -/

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a : V}

/-- All simple closed walks traverse the same undirected edges as the given cycle. -/
def UniqueCycle (c : G.Walk a a) : Prop :=
  c.IsCycle ∧ ∀ (v : V) (q : G.Walk v v), q.IsCycle → q.edgeSet = c.edgeSet

/-- The graph after deleting precisely the edges traversed by the cycle. -/
private def residual (c : G.Walk a a) : SimpleGraph V := G.deleteEdges c.edgeSet

private theorem residual_acyclic {c : G.Walk a a} (hc : UniqueCycle c) :
    (residual c).IsAcyclic := by
  intro v p hp
  let hle : residual c ≤ G := G.deleteEdges_le _
  have he := hc.2 v (p.mapLe hle) (hp.mapLe hle)
  have hnil : ¬ p.Nil := hp.not_nil
  cases p with
  | nil => exact hnil Walk.Nil.nil
  | @cons v w _ hadj p =>
    have hm : s(v, w) ∈ ((Walk.cons hadj p).mapLe hle).edgeSet := by
      exact List.mem_cons_self
    have hn := (deleteEdges_adj.mp hadj).2
    exact hn (he ▸ hm)

private theorem residual_adj_or_cycle_edge {c : G.Walk a a} {v w : V} :
    G.Adj v w ↔ (residual c).Adj v w ∨ s(v, w) ∈ c.edgeSet := by
  classical
  rw [residual, deleteEdges_adj]
  constructor
  · intro h
    by_cases he : s(v, w) ∈ c.edgeSet
    · exact Or.inr he
    · exact Or.inl ⟨h, he⟩
  · rintro (⟨h, _⟩ | h)
    · exact h
    · exact c.adj_of_mem_edges h

private theorem reach_cycle_from_walk {c : G.Walk a a} {v w : V}
    (p : G.Walk v w) (hw : w ∈ c.support) :
    ∃ r ∈ c.support, (residual c).Reachable v r := by
  induction p with
  | nil => exact ⟨_, hw, Reachable.refl _⟩
  | cons h p ih =>
    rcases residual_adj_or_cycle_edge.mp h with hr | he
    · obtain ⟨r, hm, hp⟩ := ih hw
      exact ⟨r, hm, hr.reachable.trans hp⟩
    · exact ⟨_, c.fst_mem_support_of_mem_edges he, Reachable.refl _⟩

private theorem residual_reaches_root {c : G.Walk a a} (hG : G.Connected) (v : V) :
    ∃ r ∈ c.support, (residual c).Reachable v r := by
  obtain ⟨p⟩ := hG v a
  exact reach_cycle_from_walk p c.end_mem_support

private theorem bridge_mem_of_trail {v w x y : V} (p : G.Walk v w)
    (hp : p.IsTrail) (he : s(x, y) ∈ p.edges)
    (hb : G.IsBridge s(x, y)) (q : G.Walk v w) : s(x, y) ∈ q.edges := by
  induction p with
  | nil => simp at he
  | @cons v u w hvu p ih =>
    have hpt : p.IsTrail := hp.of_cons
    rcases List.mem_cons.mp he with hhead | htail
    · change s(x, y) = s(v, u) at hhead
      have hb' : G.IsBridge s(v, u) := hhead ▸ hb
      have hh : s(v, u) ∈ (q.append p.reverse).edges :=
        isBridge_iff_forall_walk_mem_edges.mp hb' _
      have hn : s(v, u) ∉ p.edges := ((Walk.isTrail_cons hvu p).mp hp).2
      simpa [Walk.edges_append, Walk.edges_reverse, hn, hhead] using hh
    · have hn : s(x, y) ≠ s(v, u) := by
        intro h
        exact ((Walk.isTrail_cons hvu p).mp hp).2 (h ▸ htail)
      have h := ih hpt htail ((q.cons hvu.symm))
      simp [Walk.edges_cons, Sym2.eq_swap (a := u) (b := v), hn] at h
      exact h

private theorem off_cycle_isBridge {c : G.Walk a a} (hc : UniqueCycle c)
    {v w : V} (h : (residual c).Adj v w) : G.IsBridge s(v, w) := by
  obtain ⟨hadj, he⟩ := deleteEdges_adj.mp h
  apply (isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hadj)).mpr
  intro u p hp hp'
  exact he (hc.2 u p hp ▸ hp')

private theorem cycle_walk_between {c : G.Walk a a} {v w : V}
    (hv : v ∈ c.support) (hw : w ∈ c.support) :
    ∃ q : G.Walk v w, q.edgeSet ⊆ c.edgeSet := by
  classical
  have hw' : w ∈ (c.rotate v hv).support :=
    (c.mem_support_rotate_iff v hv).mpr hw
  refine ⟨(c.rotate v hv).takeUntil w hw', ?_⟩
  intro e he
  exact (c.rotate_edges v hv).mem_iff.mp (Walk.edges_takeUntil_subset_edges _ _ he)

private theorem path_between_roots_edges {c : G.Walk a a} (hc : UniqueCycle c)
    {v w : V} (hv : v ∈ c.support) (hw : w ∈ c.support)
    (p : G.Walk v w) (hp : p.IsPath) : p.edgeSet ⊆ c.edgeSet := by
  obtain ⟨q, hq⟩ := cycle_walk_between hv hw
  intro e he
  obtain ⟨x, y⟩ := e
  by_contra hn
  have hb := off_cycle_isBridge hc (deleteEdges_adj.mpr ⟨p.adj_of_mem_edges he, hn⟩)
  exact hn (hq (bridge_mem_of_trail p hp.isTrail he hb q))

private theorem residual_roots_eq {c : G.Walk a a} (hc : UniqueCycle c)
    {v w : V} (hv : v ∈ c.support) (hw : w ∈ c.support)
    (hr : (residual c).Reachable v w) : v = w := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let hle : residual c ≤ G := G.deleteEdges_le _
  have h := path_between_roots_edges hc hv hw (p.mapLe hle) (hp.mapLe hle)
  cases p with
  | nil => rfl
  | cons hadj p =>
    exact ((deleteEdges_adj.mp hadj).2 (h List.mem_cons_self)).elim

/-- Deleting the unique cycle produces trees with exactly one cycle vertex each. -/
private theorem residual_components {c : G.Walk a a} (hG : G.Connected) (hc : UniqueCycle c)
    (T : (residual c).ConnectedComponent) :
    T.toSimpleGraph.IsTree ∧ ∃! v : V, v ∈ c.support ∧ v ∈ T.supp := by
  refine ⟨(residual_acyclic hc).isTree_connectedComponent T, ?_⟩
  obtain ⟨w, hw⟩ := T.nonempty_supp
  obtain ⟨r, hr, hp⟩ := residual_reaches_root hG (c := c) w
  have hrT : r ∈ T.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hw ⊢
    exact (ConnectedComponent.sound hp).symm.trans hw
  refine ⟨r, ⟨hr, hrT⟩, ?_⟩
  intro x hx
  exact residual_roots_eq hc hx.1 hr (T.reachable_of_mem_supp hx.2 hrT)

end

section

/-! ### Indexing the native cycle and choosing the component roots -/

open SimpleGraph
open D5.S3.Combinatorics.Graph.ZeroForcing.CycleConnectedForcing
  (arc eq_arc_of_connected card_arc arc_injective)

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a} {m : ℕ}

/-- The indicated cyclic ordering is read directly from the native cycle walk. -/
private def cycleVertex (c : G.Walk a a) (i : Fin (m + 3)) : V := c.getVert i.val

private theorem cycleVertex_injective (hc : c.IsCycle) (hlen : c.length = m + 3) :
    Function.Injective (cycleVertex (m := m) c) := by
  intro i j hij
  apply Fin.ext
  have hi : i.val < c.support.dropLast.length := by
    simp [c.length_support, hlen]
  have hj : j.val < c.support.dropLast.length := by
    simp [c.length_support, hlen]
  have hval : c.support.dropLast[i.val]'hi = c.support.dropLast[j.val]'hj := by
    simpa [cycleVertex, List.getElem_dropLast, c.support_getElem_eq_getVert] using hij
  exact congrArg (fun k : Fin c.support.dropLast.length => k.val) ((List.nodup_iff_injective_getElem.mp hc.nodup_dropLast_support)
    (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) hval)

private theorem mem_cycleSupport_iff (hlen : c.length = m + 3) (x : V) :
    x ∈ c.support ↔ ∃ i : Fin (m + 3), cycleVertex c i = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases h : i < m + 3
    · exact ⟨⟨i, h⟩, hi⟩
    · have ha : c.getVert i = a := c.getVert_of_length_le (by omega)
      exact ⟨0, by simpa [cycleVertex] using ha.symm.trans hi⟩
  · rintro ⟨i, rfl⟩
    exact c.getVert_mem_support i

private theorem cycleVertex_succ (hlen : c.length = m + 3) (i : Fin (m + 3)) :
    cycleVertex c (i + 1) = c.getVert (i.val + 1) := by
  have hi := i.isLt
  change c.getVert ((i.val + 1) % (m + 3)) = _
  by_cases h : i.val + 1 < m + 3
  · rw [Nat.mod_eq_of_lt h]
  · have he : i.val + 1 = m + 3 := by omega
    rw [he, Nat.mod_self, Walk.getVert_zero, ← hlen, Walk.getVert_length]

private theorem cycleEdge_iff (hc : c.IsCycle) (hlen : c.length = m + 3) (i j : Fin (m + 3)) :
    s(cycleVertex c i, cycleVertex c j) ∈ c.edgeSet ↔ (cycleGraph (m + 3)).Adj i j := by
  have hinj := cycleVertex_injective hc hlen
  change s(cycleVertex c i, cycleVertex c j) ∈ c.edges ↔ _
  rw [c.mk_mem_edges_iff_exists, cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  constructor
  · rintro ⟨n, hn, he⟩
    let k : Fin (m + 3) := ⟨n, hlen ▸ hn⟩
    change s(cycleVertex c k, _) = _ at he
    rw [← cycleVertex_succ hlen k] at he
    rcases Sym2.eq_iff.mp he with h | h
    · exact Or.inr ((hinj h.2).symm.trans (congrArg (· + 1) (hinj h.1)))
    · exact Or.inl ((hinj h.2).symm.trans (congrArg (· + 1) (hinj h.1)))
  · rintro (rfl | rfl)
    · exact ⟨j.val, hlen.symm ▸ j.isLt, by rw [← cycleVertex_succ hlen j, Sym2.eq_swap]; rfl⟩
    · exact ⟨i.val, hlen.symm ▸ i.isLt, by rw [← cycleVertex_succ hlen i]; rfl⟩

private theorem cycleVertex_adj_iff (hc : UniqueCycle c) (hlen : c.length = m + 3)
    (i j : Fin (m + 3)) :
    G.Adj (cycleVertex c i) (cycleVertex c j) ↔ (cycleGraph (m + 3)).Adj i j := by
  rw [← cycleEdge_iff hc.1 hlen]
  constructor
  · intro h
    rcases residual_adj_or_cycle_edge.mp h with hr | he
    · exact (h.ne (residual_roots_eq hc (c.getVert_mem_support _) (c.getVert_mem_support _)
        hr.reachable)).elim
    · exact he
  · exact c.adj_of_mem_edges

/-- The native induced graph on the cycle vertices is precisely the indexed cycle. -/
private noncomputable def cycleIso (hc : UniqueCycle c) (hlen : c.length = m + 3) :
    cycleGraph (m + 3) ≃g G.induce {x | x ∈ c.support} where
  toEquiv := Equiv.ofBijective
    (fun i => ⟨cycleVertex c i, c.getVert_mem_support i⟩)
    ⟨fun _ _ h => cycleVertex_injective hc.1 hlen (congrArg Subtype.val h), by
      intro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := (mem_cycleSupport_iff hlen x).mp hx
      exact ⟨i, Subtype.ext hi⟩⟩
  map_rel_iff' := cycleVertex_adj_iff hc hlen _ _

/-- The native root of a vertex, found in the actual edge-deleted graph. -/
private noncomputable def root (c : G.Walk a a) (hG : G.Connected) (v : V) : V :=
  (residual_reaches_root (c := c) hG v).choose

private theorem root_mem_support (hG : G.Connected) (v : V) : root c hG v ∈ c.support :=
  (residual_reaches_root (c := c) hG v).choose_spec.1

private theorem reachable_root (hG : G.Connected) (v : V) : (residual c).Reachable v (root c hG v) :=
  (residual_reaches_root (c := c) hG v).choose_spec.2

private theorem root_eq_of_reachable (hc : UniqueCycle c) (hG : G.Connected) {v w : V}
    (h : (residual c).Reachable v w) : root c hG v = root c hG w :=
  residual_roots_eq hc (root_mem_support hG v) (root_mem_support hG w)
    ((reachable_root hG v).symm.trans (h.trans (reachable_root hG w)))

private theorem root_eq_self (hc : UniqueCycle c) (hG : G.Connected) {v : V} (hv : v ∈ c.support) :
    root c hG v = v :=
  residual_roots_eq hc (root_mem_support hG v) hv (reachable_root hG v).symm

private theorem root_eq_iff_reachable (hc : UniqueCycle c) (hG : G.Connected) (v w : V) :
    root c hG v = root c hG w ↔ (residual c).Reachable v w :=
  ⟨fun h => (reachable_root hG v).trans (h ▸ (reachable_root hG w).symm),
   root_eq_of_reachable hc hG⟩

private theorem adj_iff_residual_or_indexed_cycle (hc : UniqueCycle c) (hlen : c.length = m + 3)
    (v w : V) :
    G.Adj v w ↔ (residual c).Adj v w ∨
      ∃ i j : Fin (m + 3), cycleVertex c i = v ∧ cycleVertex c j = w ∧
        (cycleGraph (m + 3)).Adj i j := by
  rw [residual_adj_or_cycle_edge (c := c)]
  apply or_congr_right
  constructor
  · intro he
    obtain ⟨i, rfl⟩ := (mem_cycleSupport_iff hlen v).mp (c.fst_mem_support_of_mem_edges he)
    obtain ⟨j, rfl⟩ := (mem_cycleSupport_iff hlen w).mp (c.snd_mem_support_of_mem_edges he)
    exact ⟨i, j, rfl, rfl, (cycleEdge_iff hc.1 hlen i j).mp he⟩
  · rintro ⟨i, j, rfl, rfl, h⟩
    exact (cycleEdge_iff hc.1 hlen i j).mpr h

end

section

/-! ### Selected vertices on the cycle -/

open SimpleGraph
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite
open D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation
  (connectedForcing coefficient)
open D5.S3.Combinatorics.Graph.ZeroForcing.ContingentThreshold
  (LegalRun chronological_iff_zero_forcing)
open D5.S3.Combinatorics.Graph.ZeroForcing.CycleConnectedForcing
  (arc eq_arc_of_connected card_arc arc_injective)

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a} {m : ℕ}

/-- Indices whose actual cycle vertices are selected. -/
private noncomputable def selectedIndices [DecidableEq V] (c : G.Walk a a) (S : Finset V) :
    Finset (Fin (m + 3)) :=
  Finset.univ.filter (fun i => cycleVertex c i ∈ S)

@[simp] private theorem mem_selectedIndices [DecidableEq V] {S : Finset V} {i : Fin (m + 3)} :
    i ∈ selectedIndices (m := m) c S ↔ cycleVertex c i ∈ S := by
  simp [selectedIndices]

private theorem adjacent_roots_eq_of_subsingleton (hG : G.Connected) (hc : UniqueCycle c)
    {S : Set V} (hS : (S ∩ {v | v ∈ c.support}).Subsingleton)
    {u v : S} (h : (G.induce S).Adj u v) : root c hG u = root c hG v := by
  rcases (residual_adj_or_cycle_edge (c := c)).mp (induce_adj.mp h) with hr | he
  · exact root_eq_of_reachable hc hG hr.reachable
  · have hu := c.fst_mem_support_of_mem_edges he
    have hv := c.snd_mem_support_of_mem_edges he
    exact congrArg (root c hG) (hS ⟨u.property, hu⟩ ⟨v.property, hv⟩)

private theorem connected_small_cycle_same_root (hG : G.Connected) (hc : UniqueCycle c)
    {S : Set V} (hconn : (G.induce S).Connected)
    (hS : (S ∩ {v | v ∈ c.support}).Subsingleton) :
    ∃ r ∈ c.support, ∀ v ∈ S, root c hG v = r := by
  obtain ⟨u⟩ := hconn.nonempty
  refine ⟨root c hG u, root_mem_support hG u, ?_⟩
  intro v hv
  have walkRoots : ∀ (x y : S), (G.induce S).Walk x y → root c hG x = root c hG y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (adjacent_roots_eq_of_subsingleton hG hc hS hadj).trans ih
  obtain ⟨p⟩ := hconn ⟨v, hv⟩ u
  exact walkRoots ⟨v, hv⟩ u p

/-- A fort can be certified by exhibiting a second distinct neighbor for every entering edge. -/
private theorem isFort_of_second_neighbor [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {F : Finset V} (hF : F.Nonempty)
    (hsecond : ∀ v ∉ F, ∀ w ∈ F, G.Adj v w →
      ∃ z ∈ F, G.Adj v z ∧ z ≠ w) : IsFort G F := by
  refine ⟨hF, fun v hv hcard => ?_⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hwm : w ∈ finiteNeighbors G v ∩ F := by simp [hw]
  simp only [Finset.mem_inter, finiteNeighbors, Finset.mem_filter, Finset.mem_univ,
    true_and] at hwm
  obtain ⟨z, hz, hza, hzw⟩ := hsecond v hv w hwm.2 hwm.1
  have hzm : z ∈ finiteNeighbors G v ∩ F := by simp [finiteNeighbors, hza, hz]
  exact hzw (by simpa [hw] using hzm)

/-- The union of every rooted component except the one at the specified cycle root. -/
private noncomputable def otherRootComponents [Fintype V] (c : G.Walk a a) (hG : G.Connected) (r : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun v => root c hG v ≠ r)

@[simp] private theorem mem_otherRootComponents [Fintype V] {hG : G.Connected} {r v : V} :
    v ∈ otherRootComponents c hG r ↔ root c hG v ≠ r := by
  classical
  simp [otherRootComponents]

private theorem otherRootComponents_isFort [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.Connected) (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {r : V} (hr : r ∈ c.support) :
    IsFort G (otherRootComponents c hG r) := by
  classical
  obtain ⟨i, rfl⟩ := (mem_cycleSupport_iff hlen r).mp hr
  let plus := cycleVertex c (i + 1)
  let minus := cycleVertex c (i - 1)
  have hplusAdj : (cycleGraph (m + 3)).Adj i (i + 1) := by
    change i + 1 ∈ (cycleGraph (m + 3)).neighborSet i
    rw [cycleGraph_neighborSet]
    simp
  have hminusAdj : (cycleGraph (m + 3)).Adj i (i - 1) := by
    change i - 1 ∈ (cycleGraph (m + 3)).neighborSet i
    rw [cycleGraph_neighborSet]
    simp
  have hp : G.Adj (cycleVertex c i) plus := (cycleVertex_adj_iff hc hlen _ _).mpr hplusAdj
  have hm : G.Adj (cycleVertex c i) minus := (cycleVertex_adj_iff hc hlen _ _).mpr hminusAdj
  have hpm : minus ≠ plus := by
    intro h
    have he := cycleVertex_injective hc.1 hlen h
    have hd := cycleGraph_degree_three_le (n := m) (v := i)
    rw [cycleGraph_degree_two_le, he] at hd
    simp at hd
  have hpF : plus ∈ otherRootComponents c hG (cycleVertex c i) := by
    have hs : plus ∈ c.support := c.getVert_mem_support _
    rw [mem_otherRootComponents, root_eq_self hc hG hs]
    exact hp.ne.symm
  have hmF : minus ∈ otherRootComponents c hG (cycleVertex c i) := by
    have hs : minus ∈ c.support := c.getVert_mem_support _
    rw [mem_otherRootComponents, root_eq_self hc hG hs]
    exact hm.ne.symm
  refine isFort_of_second_neighbor ⟨plus, hpF⟩ ?_
  intro v hv w hw hadj
  have hrv : root c hG v = cycleVertex c i := by simpa using hv
  have hrw : root c hG w ≠ cycleVertex c i := by simpa using hw
  rcases residual_adj_or_cycle_edge.mp hadj with h | h
  · exact (hrw ((root_eq_of_reachable hc hG h.reachable).symm.trans hrv)).elim
  · have hv' : v = cycleVertex c i :=
      (root_eq_self hc hG (c.fst_mem_support_of_mem_edges h)).symm.trans hrv
    subst v
    by_cases hw' : plus = w
    · exact ⟨minus, hmF, hm, fun h => hpm (h.trans hw'.symm)⟩
    · exact ⟨plus, hpF, hp, hw'⟩

private theorem two_selected_cycle_vertices [Fintype V] [DecidableEq V]
    (hG : G.Connected) (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {S : Finset V} (hS : connectedForcing G S) : 2 ≤ (selectedIndices (m := m) c S).card := by
  classical
  by_contra! hcard
  have hsub : ((S : Set V) ∩ {v | v ∈ c.support}).Subsingleton := by
    intro x hx y hy
    obtain ⟨i, rfl⟩ := (mem_cycleSupport_iff hlen x).mp hx.2
    obtain ⟨j, rfl⟩ := (mem_cycleSupport_iff hlen y).mp hy.2
    have h := Finset.card_le_one.mp (show (selectedIndices (m := m) c S).card ≤ 1 by omega)
        i (mem_selectedIndices.mpr hx.1) j (mem_selectedIndices.mpr hy.1)
    exact congrArg (cycleVertex c) h
  obtain ⟨r, hr, hall⟩ := connected_small_cycle_same_root hG hc hS.1 hsub
  have hF := otherRootComponents_isFort hG hc hlen hr
  have hd : Disjoint S (otherRootComponents c hG r) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    exact mem_otherRootComponents.mp hw (hall v hv)
  obtain ⟨w, hw⟩ := hF.1
  exact IsFort.not_black_of_disjoint G S _ hF hd hw (hS.2 w)

/-- Every legal chronological run from a connected selection starts on at least two cycle vertices. -/
private theorem chronological_two_selected_cycle_vertices [Fintype V] [DecidableEq V]
    (hG : G.Connected) (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {S : Finset V} (hS : (G.induce (S : Set V)).Connected)
    (hrun : ∃ L, LegalRun G S L Finset.univ) : 2 ≤ (selectedIndices (m := m) c S).card :=
  two_selected_cycle_vertices hG hc hlen
    ⟨hS, (chronological_iff_zero_forcing G S).mp hrun⟩

private theorem lift_cycle_walk [DecidableEq V] (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {S : Finset V} {u v : (S : Set V)} (p : (G.induce (S : Set V)).Walk u v)
    (he : ∀ {x y : (S : Set V)}, s(x, y) ∈ p.edges → s(x.val, y.val) ∈ c.edgeSet)
    {i j : Fin (m + 3)} (hi : cycleVertex c i = u.val) (hj : cycleVertex c j = v.val)
    (hI : i ∈ selectedIndices (m := m) c S) (hJ : j ∈ selectedIndices (m := m) c S) :
    ((cycleGraph (m + 3)).induce (selectedIndices (m := m) c S : Set (Fin (m + 3)))).Reachable
      ⟨i, hI⟩ ⟨j, hJ⟩ := by
  induction p generalizing i with
  | nil =>
    have h := cycleVertex_injective hc.1 hlen (hi.trans hj.symm)
    subst j
    exact Reachable.refl _
  | @cons u w v h p ih =>
    have hew : s(u.val, w.val) ∈ c.edgeSet := he List.mem_cons_self
    obtain ⟨k, hk⟩ := (mem_cycleSupport_iff hlen w.val).mp (c.snd_mem_support_of_mem_edges hew)
    have hkS : k ∈ selectedIndices (m := m) c S := mem_selectedIndices.mpr (hk ▸ w.property : _)
    have hik : (cycleGraph (m + 3)).Adj i k := (cycleEdge_iff hc.1 hlen i k).mp (by rwa [hi, hk])
    refine (Adj.reachable (G := (cycleGraph (m + 3)).induce _) (u := ⟨i, hI⟩)
       (v := ⟨k, hkS⟩) hik).trans (ih (fun hxy => he (List.mem_cons_of_mem _ hxy)) hk hj hkS)

private theorem selectedIndices_connected [DecidableEq V] (hc : UniqueCycle c)
    (hlen : c.length = m + 3) {S : Finset V} (hS : (G.induce (S : Set V)).Connected)
    (hA : (selectedIndices (m := m) c S).Nonempty) :
    ((cycleGraph (m + 3)).induce (selectedIndices (m := m) c S : Set (Fin (m + 3)))).Connected := by
  rw [connected_iff]
  refine ⟨?_, ?_⟩
  · intro i j
    let u : (S : Set V) := ⟨cycleVertex c i.val, mem_selectedIndices.mp i.property⟩
    let v : (S : Set V) := ⟨cycleVertex c j.val, mem_selectedIndices.mp j.property⟩
    obtain ⟨p, hp⟩ := hS.exists_isPath u v
    let emb : G.induce (S : Set V) ↪g G := Embedding.induce (S : Set V)
    have hcycle := path_between_roots_edges hc (c.getVert_mem_support i.val)
      (c.getVert_mem_support j.val) (p.map emb.toHom) (hp.map emb.injective)
    apply lift_cycle_walk hc hlen p (i := i.val) (j := j.val) ?_ rfl rfl i.property j.property
    intro x y hxy
    have hm : s(x.val, y.val) ∈ (p.map emb.toHom).edges := by
      rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨s(x, y), hxy, rfl⟩
    exact hcycle hm
  · obtain ⟨i, hi⟩ := hA
    exact ⟨⟨i, hi⟩⟩

/-- The selected cycle vertices of a connected forcing set form the full cycle or a unique arc. -/
private theorem selectedIndices_full_or_arc [Fintype V] [DecidableEq V]
    (hG : G.Connected) (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {S : Finset V} (hS : connectedForcing G S) :
    selectedIndices (m := m) c S = Finset.univ ∨
      ∃! p : Fin (m + 3) × ℕ, 2 ≤ p.2 ∧ p.2 < m + 3 ∧ selectedIndices (m := m) c S = arc p.1 p.2 := by
  classical
  let A := selectedIndices (m := m) c S
  have hA : 2 ≤ A.card := two_selected_cycle_vertices hG hc hlen hS
  by_cases hfull : A = Finset.univ
  · exact Or.inl hfull
  right
  have hAc : A.card < m + 3 := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
  have hex : ∃ v, v ∉ A := by
    by_contra! h
    exact hfull (Finset.eq_univ_of_forall h)
  obtain ⟨v, hv⟩ := hex
  have hApos : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, k, hk, he⟩ := eq_arc_of_connected A v hv
    (selectedIndices_connected hc hlen hS.1 hApos)
  have hmin : A.card = min (m + 3) k := congrArg Finset.card he |>.trans (card_arc i k)
  have hk' : k < m + 3 := by omega
  have hcard : A.card = k := hmin.trans (min_eq_right hk'.le)
  refine ⟨(i, k), ⟨by omega, hk', he⟩, ?_⟩
  rintro ⟨j, l⟩ ⟨hl, hl', he'⟩
  change A = arc j l at he'
  have hlcard : A.card = l := by rw [he', card_arc, min_eq_right hl'.le]
  have hkl : l = k := by omega
  rw [hkl] at he' ⊢
  have hij : j = i := arc_injective k hk hk' (he'.symm.trans he)
  subst j
  rfl

end

section

/-! ### Parent and child edges in the native graph -/

open SimpleGraph
open Relation (ReflTransGen)

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a}
variable {hG : G.Connected}

/-- A vertex's distance from its own native residual root. -/
private noncomputable def depth (c : G.Walk a a) (hG : G.Connected) (v : V) : ℕ :=
  (residual c).dist (root c hG v) v

/-- Point each residual edge away from the root of its component. -/
private def Child (c : G.Walk a a) (hG : G.Connected) (u v : V) : Prop :=
  (residual c).Adj u v ∧ depth c hG v = depth c hG u + 1

private def Descendant (c : G.Walk a a) (hG : G.Connected) : V → V → Prop :=
  ReflTransGen (Child c hG)

private theorem depth_eq_zero_iff (hc : UniqueCycle c) (v : V) :
    depth c hG v = 0 ↔ v ∈ c.support := by
  rw [depth, (reachable_root hG v).symm.dist_eq_zero_iff]
  exact ⟨fun e => e ▸ root_mem_support hG v, fun hv => root_eq_self hc hG hv⟩

private theorem residual_adj_iff_child (hc : UniqueCycle c) {u v : V} :
    (residual c).Adj u v ↔ Child c hG u v ∨ Child c hG v u := by
  constructor
  · intro huv
    have hr := root_eq_of_reachable hc hG huv.reachable
    have he := (residual_acyclic hc).dist_eq_dist_add_one_of_adj_of_reachable (root c hG u) huv
      (reachable_root hG u).symm
    rcases he with he | he
    · exact Or.inr ⟨huv.symm, by simpa [depth, hr] using he⟩
    · exact Or.inl ⟨huv, by simpa [depth, hr] using he⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm

private theorem rooted_path_length (hc : UniqueCycle c) {r v : V}
    (p : (residual c).Walk r v) (hp : p.IsPath) :
    p.length = (residual c).dist r v := by
  obtain ⟨q, hq, hlen⟩ := p.reachable.exists_path_of_dist
  have h := (residual_acyclic hc).subsingleton_path r v |>.elim
    (⟨p, hp⟩ : (residual c).Path r v) ⟨q, hq⟩
  have hpq : p = q := congrArg Subtype.val h
  exact hpq ▸ hlen

private theorem eq_penultimate_of_child (hc : UniqueCycle c) {u v : V}
    (h : Child c hG u v) {p : (residual c).Walk (root c hG v) v} (hp : p.IsPath) :
    u = p.penultimate := by
  have hroot := root_eq_of_reachable hc hG h.1.reachable
  have hr : (residual c).Reachable (root c hG v) u := hroot ▸ (reachable_root hG u).symm
  obtain ⟨q, hq, hqLen⟩ := hr.exists_path_of_dist
  have hpLen := rooted_path_length hc p hp
  have hu : u ∈ p.support := by
    by_contra hn
    have hv := (residual_acyclic hc).mem_support_of_ne_mem_support_of_adj_of_isPath
      hq hp h.1 hn
    have hpc := (residual_acyclic hc).path_concat hp hq h.1.symm hv
    have he : q.length = p.length + 1 := by simp [hpc]
    have hd := h.2
    simp only [depth, hroot] at hd
    omega
  exact (residual_acyclic hc).eq_penultimate_of_adj_end hp h.1.symm hu

private theorem child_parent_unique (hc : UniqueCycle c) {u v w : V}
    (hu : Child c hG u w) (hv : Child c hG v w) : u = v := by
  obtain ⟨p, hp⟩ := (reachable_root hG w).symm.exists_isPath
  exact (eq_penultimate_of_child hc hu hp).trans (eq_penultimate_of_child hc hv hp).symm

private theorem child_has_parent (hc : UniqueCycle c) {v : V} (hv : v ∉ c.support) :
    ∃! u, Child c hG u v := by
  obtain ⟨p, hp⟩ := (reachable_root hG v).symm.exists_isPath
  have hne : root c hG v ≠ v := fun e => hv (e ▸ root_mem_support hG v)
  have hnil : ¬p.Nil := Walk.not_nil_of_ne hne
  have hadj := p.adj_penultimate hnil
  have hroot := root_eq_of_reachable hc hG hadj.reachable
  have hlen := Walk.length_dropLast_add_one hnil
  have hpLen := rooted_path_length hc p hp
  have hqLen := rooted_path_length hc p.dropLast hp.dropLast
  refine ⟨p.penultimate, ⟨hadj, ?_⟩, fun u hu => eq_penultimate_of_child hc hu hp⟩
  simp only [depth, hroot]
  omega

private theorem descendant_root (hc : UniqueCycle c) {u v : V} (h : Descendant c hG u v) :
    root c hG u = root c hG v := by
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (root_eq_of_reachable hc hG hab.1.reachable)

private theorem descendant_depth_le {u v : V} (h : Descendant c hG u v) :
    depth c hG u ≤ depth c hG v := by
  induction h with
  | refl => rfl
  | tail _ hab ih => have := hab.2; omega

private theorem descendant_depth_lt {u v : V} (h : Descendant c hG u v) (hne : u ≠ v) :
    depth c hG u < depth c hG v := by
  rcases ReflTransGen.cases_head h with he | ⟨w, hw, hwv⟩
  · exact (hne he).elim
  · have := descendant_depth_le hwv
    have := hw.2
    omega

/-- Downward descendants of a child attach to the rest of the native graph at one edge. -/
private theorem child_subtree_boundary (hc : UniqueCycle c) {p w v u : V} (hpw : Child c hG p w)
    (hv : Descendant c hG w v) (hu : ¬ Descendant c hG w u) (hadj : G.Adj u v) :
    u = p ∧ v = w := by
  have hd := descendant_depth_le hv
  have hpos := hpw.2
  have hvc : v ∉ c.support := by
    intro h
    have hz := (depth_eq_zero_iff (hG := hG) hc v).mpr h
    omega
  rcases residual_adj_or_cycle_edge.mp hadj with hr | he
  · rcases (residual_adj_iff_child hc (hG := hG)).mp hr with huv | hvu
    · rcases ReflTransGen.cases_tail hv with rfl | ⟨x, hx, hxv⟩
      · exact ⟨child_parent_unique hc huv hpw, rfl⟩
      · exact (hu ((child_parent_unique hc hxv huv) ▸ hx)).elim
    · exact (hu (hv.tail hvu)).elim
  · exact (hvc (c.snd_mem_support_of_mem_edges he)).elim

/-- Each vertex belongs to the descendant set of its actual cycle root. -/
private theorem descendant_of_root (hc : UniqueCycle c) (v : V) :
    Descendant c hG (root c hG v) v := by
  generalize he : depth c hG v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v ∈ c.support
    · rw [root_eq_self hc hG hv]
      exact ReflTransGen.refl
    · obtain ⟨p, hp, _⟩ := child_has_parent (hG := hG) hc hv
      have hd := hp.2
      have hpv := ih (depth c hG p) (by omega) p rfl
      have hr := root_eq_of_reachable hc hG hp.1.reachable
      rw [← hr]
      exact hpv.tail hp

/-- Distinct children of one vertex have disjoint descendant sets. -/
private theorem siblings_descendants_disjoint (hc : UniqueCycle c) {p x y v : V}
    (hx : Child c hG p x) (hy : Child c hG p y) (hne : x ≠ y)
    (hX : Descendant c hG x v) (hY : Descendant c hG y v) : False := by
  have he : depth c hG x = depth c hG y := hx.2.trans hy.2.symm
  induction hX with
  | refl =>
    have hl := descendant_depth_lt hY hne.symm
    omega
  | @tail u w hXu huw ih =>
    rcases ReflTransGen.cases_tail hY with he' | ⟨z, hz, hzw⟩
    · subst w
      have := descendant_depth_le hXu
      have := huw.2
      omega
    · have hzu := child_parent_unique hc hzw huw
      subst z
      exact ih hz

/-- The neighbors in the original graph consist of the parent, the children, and cycle neighbors at roots. -/
private theorem native_adj_iff_child_or_cycle (hc : UniqueCycle c) {m : ℕ}
    (hlen : c.length = m + 3) (u v : V) :
    G.Adj u v ↔ Child c hG u v ∨ Child c hG v u ∨
      ∃ i j : Fin (m + 3), cycleVertex c i = u ∧ cycleVertex c j = v ∧
        (cycleGraph (m + 3)).Adj i j := by
  rw [adj_iff_residual_or_indexed_cycle hc hlen, residual_adj_iff_child hc, or_assoc]

end

section

/-! ### Forcing within the attached trees -/

open SimpleGraph
open Relation (ReflTransGen)
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite
open D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation (connectedForcing)
open D5.S3.Combinatorics.Graph.ZeroForcing.ContingentThreshold
  (LegalRun chronological_iff_zero_forcing)

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a} {hG : G.Connected}
variable {S : Set V}

/-- The selected vertices in each rooted tree are closed under taking parents. -/
private def ParentClosed (c : G.Walk a a) (hG : G.Connected) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, Child c hG u v → v ∈ S → u ∈ S

/-- At every vertex, at most one child is initially white. -/
private def AtMostOneWhiteChild (c : G.Walk a a) (hG : G.Connected) (S : Set V) : Prop :=
  ∀ ⦃u x y : V⦄, Child c hG u x → x ∉ S → Child c hG u y → y ∉ S → x = y

private theorem parentClosed_of_connected (hc : UniqueCycle c)
    (hconn : (G.induce S).Connected) (hr : ∃ r ∈ S, r ∈ c.support) :
    ParentClosed c hG S := by
  obtain ⟨r, hrS, hrc⟩ := hr
  intro p w hpw hw
  have hrOut : ¬ Descendant c hG w r := by
    intro h
    have hle := descendant_depth_le h
    have hpos := hpw.2
    have hz := (depth_eq_zero_iff (hG := hG) hc r).mpr hrc
    omega
  have walkCrossing : ∀ x y : S, (G.induce S).Walk x y →
      ¬ Descendant c hG w x.val → Descendant c hG w y.val → p ∈ S := by
    intro x y q
    induction q with
    | nil => exact fun h₁ h₂ => (h₁ h₂).elim
    | @cons u v z hadj q ih =>
      intro hu hz
      by_cases hv : Descendant c hG w v.val
      · exact (child_subtree_boundary hc hpw hv hu (induce_adj.mp hadj)).1 ▸ u.property
      · exact ih hv hz
  obtain ⟨q⟩ := hconn ⟨r, hrS⟩ ⟨w, hw⟩
  exact walkCrossing ⟨r, hrS⟩ ⟨w, hw⟩ q hrOut ReflTransGen.refl

private theorem ParentClosed.ancestor_mem (hP : ParentClosed c hG S) {u v : V}
    (h : Descendant c hG u v) (hv : v ∈ S) : u ∈ S := by
  induction h with
  | refl => exact hv
  | tail _ he ih => exact ih (hP he hv)

private theorem ParentClosed.root_mem (hc : UniqueCycle c) (hP : ParentClosed c hG S)
    {v : V} (hv : v ∈ S) : root c hG v ∈ S :=
  hP.ancestor_mem (descendant_of_root hc v) hv

private theorem ParentClosed.reaches_root (hc : UniqueCycle c) (hP : ParentClosed c hG S)
    (v : S) :
    (G.induce S).Reachable v ⟨root c hG v, hP.root_mem hc v.property⟩ := by
  have walkUp : ∀ {u w : V}, (hd : Descendant c hG u w) → (hw : w ∈ S) →
      (G.induce S).Reachable ⟨w, hw⟩ ⟨u, hP.ancestor_mem hd hw⟩ := by
    intro u w hd
    induction hd with
    | refl => exact fun _ => Reachable.refl _
    | @tail x y _ hxy ih =>
      intro hy
      have hx := hP hxy hy
      have hadj : (G.induce S).Adj ⟨y, hy⟩ ⟨x, hx⟩ :=
        induce_adj.mpr ((G.deleteEdges_le c.edgeSet) hxy.1).symm
      exact hadj.reachable.trans (ih hx)
  exact walkUp (descendant_of_root hc v) v.property

private theorem connected_of_parentClosed_and_cycle [DecidableEq V] {m : ℕ}
    (hc : UniqueCycle c) (hlen : c.length = m + 3) {T : Finset V}
    (hP : ParentClosed c hG (T : Set V))
    (hA : ((cycleGraph (m + 3)).induce
      (selectedIndices (m := m) c T : Set (Fin (m + 3)))).Connected) :
    (G.induce (T : Set V)).Connected := by
  let f : (cycleGraph (m + 3)).induce (selectedIndices (m := m) c T : Set (Fin (m+3))) →g
      G.induce (T : Set V) := {
    toFun := fun i => ⟨cycleVertex c i.val, mem_selectedIndices.mp i.property⟩
    map_rel' := fun {i j} h => induce_adj.mpr
      ((cycleVertex_adj_iff hc hlen i.val j.val).mpr (induce_adj.mp h)) }
  rw [connected_iff]
  refine ⟨?_, hA.nonempty.map f⟩
  intro u v
  have hu := hP.reaches_root hc u
  have hv := hP.reaches_root hc v
  obtain ⟨i, hi⟩ := (mem_cycleSupport_iff hlen _).mp (root_mem_support hG u.val)
  obtain ⟨j, hj⟩ := (mem_cycleSupport_iff hlen _).mp (root_mem_support hG v.val)
  let i' : (selectedIndices (m := m) c T : Set (Fin (m+3))) :=
    ⟨i, mem_selectedIndices.mpr (hi ▸ hP.root_mem hc u.property : _)⟩
  let j' : (selectedIndices (m := m) c T : Set (Fin (m+3))) :=
    ⟨j, mem_selectedIndices.mpr (hj ▸ hP.root_mem hc v.property : _)⟩
  have p := (hA i' j').map f
  have hi' : f i' = ⟨root c hG u.val, hP.root_mem hc u.property⟩ := Subtype.ext hi
  have hj' : f j' = ⟨root c hG v.val, hP.root_mem hc v.property⟩ := Subtype.ext hj
  rw [hi', hj'] at p
  exact hu.trans (p.trans hv.symm)

/-- The union of two completely white sibling subtrees is a fort. -/
private theorem siblingSubtrees_fort [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hc : UniqueCycle c) {p x y : V}
    (hx : Child c hG p x) (hy : Child c hG p y) (hne : x ≠ y) :
    ∃ F : Finset V, IsFort G F ∧ ∀ v, v ∈ F ↔ Descendant c hG x v ∨ Descendant c hG y v := by
  classical
  let F := Finset.univ.filter (fun v => Descendant c hG x v ∨ Descendant c hG y v)
  have hF : ∀ v, v ∈ F ↔ Descendant c hG x v ∨ Descendant c hG y v := by
    intro v
    simp [F]
  have hxm : x ∈ F := (hF x).mpr (Or.inl ReflTransGen.refl)
  have hym : y ∈ F := (hF y).mpr (Or.inr ReflTransGen.refl)
  refine ⟨F, isFort_of_second_neighbor ⟨x, hxm⟩ ?_, hF⟩
  intro u hu w hw hadj
  have hnot : ¬ Descendant c hG x u ∧ ¬ Descendant c hG y u :=
    not_or.mp (mt (hF u).mpr hu)
  rcases (hF w).mp hw with hwx | hwy
  · obtain ⟨rfl, rfl⟩ := child_subtree_boundary hc hx hwx hnot.1 hadj
    exact ⟨y, hym, (G.deleteEdges_le c.edgeSet) hy.1, hne.symm⟩
  · obtain ⟨rfl, rfl⟩ := child_subtree_boundary hc hy hwy hnot.2 hadj
    exact ⟨x, hxm, (G.deleteEdges_le c.edgeSet) hx.1, hne⟩

private theorem atMostOneWhiteChild_of_forces [Fintype V] [DecidableEq V]
    (hc : UniqueCycle c) {T : Finset V} (hP : ParentClosed c hG (T : Set V))
    (hZ : IsZeroForcing G (T : Set V)) : AtMostOneWhiteChild c hG (T : Set V) := by
  classical
  intro p x y hx hxW hy hyW
  by_contra hne
  obtain ⟨F, hfort, hF⟩ := siblingSubtrees_fort hc hx hy hne
  have hd : Disjoint T F := by
    rw [Finset.disjoint_left]
    intro v hv hvF
    rcases (hF v).mp hvF with h | h
    · exact hxW (hP.ancestor_mem h hv)
    · exact hyW (hP.ancestor_mem h hv)
  obtain ⟨v, hv⟩ := hfort.1
  exact IsFort.not_black_of_disjoint G T F hfort hd hv (hZ v)

/-- If the cycle is colored, each remaining vertex can be colored from its parent. -/
private theorem force_after_cycle (hc : UniqueCycle c) {m : ℕ} (hlen : c.length = m + 3)
    (hW : AtMostOneWhiteChild c hG S) (hC : ∀ v ∈ c.support, Black G S v) :
    IsZeroForcing G S := by
  classical
  intro v
  generalize he : depth c hG v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hvC : v ∈ c.support
    · exact hC v hvC
    by_cases hvS : v ∈ S
    · exact Black.init hvS
    obtain ⟨u, hu, _⟩ := child_has_parent (hG := hG) hc hvC
    have hdepth := hu.2
    refine Black.force (ih _ (by omega) u rfl) ((G.deleteEdges_le c.edgeSet) hu.1) ?_
    intro w huw hwv
    rcases (native_adj_iff_child_or_cycle (hG := hG) hc hlen u w).mp huw with
      hw | hw | ⟨i, j, hi, hj, hij⟩
    · by_contra hn
      have hwnt : w ∉ S := fun h => hn (Black.init h)
      exact hwv (hW hw hwnt hu hvS)
    · have := hw.2
      exact ih _ (by omega) w rfl
    · exact hC w (hj ▸ c.getVert_mem_support j.val)

private theorem chronological_force_after_cycle [Fintype V] [DecidableEq V]
    (hc : UniqueCycle c) {m : ℕ} (hlen : c.length = m + 3) {T : Finset V}
    (hW : AtMostOneWhiteChild c hG (T : Set V))
    (hC : ∀ v ∈ c.support, Black G (T : Set V) v) :
    ∃ L, LegalRun G T L Finset.univ :=
  (chronological_iff_zero_forcing G T).mpr (force_after_cycle hc hlen hW hC)

end

end D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic
