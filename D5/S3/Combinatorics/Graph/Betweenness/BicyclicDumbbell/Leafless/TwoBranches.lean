/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/TwoBranches
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Classify leafless bicyclic graphs with two degree-three vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.MostafaLeafless

open SimpleGraph
open scoped Sym2

namespace MostafaTwoBranches

set_option autoImplicit false

variable {V : Type*} {G R : SimpleGraph V} {u v : V}

private theorem reachable_of_two_odd [Fintype V] [DecidableRel R.Adj]
    (hu : Odd (R.degree u))
    (hodd : ∀ x, Odd (R.degree x) → x = u ∨ x = v) : R.Reachable u v := by
  classical
  let C := R.connectedComponentMk u
  let a : C := ⟨u, rfl⟩
  let : Fintype C := Fintype.ofFinite C
  let inc : C.toSimpleGraph ↪g R := Embedding.induce C.supp
  have hdeg (x : C) : R.degree x.val = C.toSimpleGraph.degree x := by
    apply inc.degree_eq_of_neighborSet_subset_range
    intro y hxy
    exact ⟨⟨y, C.mem_supp_of_adj_mem_supp x.property hxy⟩, rfl⟩
  obtain ⟨b, hba, hb⟩ := C.toSimpleGraph.exists_ne_odd_degree_of_exists_odd_degree a
    (by rwa [← hdeg a])
  have hbu : b.val ≠ u := fun h => hba (Subtype.ext h)
  have hbv := (hodd b.val (by rwa [hdeg])).resolve_left hbu
  have hm := b.property
  rw [hbv] at hm
  exact (ConnectedComponent.eq.mp ((C.mem_supp_iff v).mp hm)).symm

private theorem cycle_of_zero_or_two [Fintype V] [DecidableRel R.Adj]
    (hdegrees : ∀ x, R.degree x = 0 ∨ R.degree x = 2) (hpos : 0 < R.degree u) :
    ∃ (x : V) (p : R.Walk x x), p.IsCycle := by
  classical
  by_contra! hn
  have hforest : R.IsAcyclic := fun x p hp => hn x p hp
  obtain ⟨y, hy⟩ := (R.degree_pos_iff_exists_adj u).mp hpos
  let C := R.connectedComponentMk u
  have hu : u ∈ C.supp := rfl
  have hyC : y ∈ C.supp := C.mem_supp_of_adj_mem_supp hu hy
  let : Nontrivial C := ⟨⟨⟨u, hu⟩, ⟨y, hyC⟩, fun h => hy.ne (congrArg Subtype.val h)⟩⟩
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨x, hx⟩ := (hforest.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  let inc : C.toSimpleGraph ↪g R := Embedding.induce C.supp
  have hnbr : R.neighborSet x.val ⊆ Set.range inc := by
    intro z hxz
    exact ⟨⟨z, C.mem_supp_of_adj_mem_supp x.property hxz⟩, rfl⟩
  have hdeg := inc.degree_eq_of_neighborSet_subset_range (v := x) hnbr
  change R.degree x.val = C.toSimpleGraph.degree x at hdeg
  rw [hx] at hdeg
  have := hdegrees x.val
  omega

private theorem ncard_neighbors_of_not_mem_support (p : G.Walk u v) {x : V}
    (hx : x ∉ p.support) : (p.toSubgraph.neighborSet x).ncard = 0 := by
  have hempty : p.toSubgraph.neighborSet x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hx (p.mem_verts_toSubgraph.mp (Subgraph.Adj.fst_mem (H := p.toSubgraph) hy))
  rw [hempty, Set.ncard_empty]

private theorem path_ncard_neighbors [DecidableEq V] {p : G.Walk u v} (hp : p.IsPath)
    (huv : u ≠ v) (x : V) :
    (p.toSubgraph.neighborSet x).ncard =
      if x = u ∨ x = v then 1 else if x ∈ p.support then 2 else 0 := by
  have hnil := Walk.not_nil_of_ne huv (p := p)
  by_cases hxu : x = u
  · subst x
    simp [hp.neighborSet_toSubgraph_startpoint hnil]
  by_cases hxv : x = v
  · subst x
    simp [hp.neighborSet_toSubgraph_endpoint hnil]
  by_cases hx : x ∈ p.support
  · obtain ⟨i, hi, hle⟩ := p.mem_support_iff_exists_getVert.mp hx
    have hi0 : i ≠ 0 := by
      intro hz
      subst i
      exact hxu (by simpa using hi.symm)
    have hil : i < p.length := by
      refine lt_of_le_of_ne hle ?_
      intro he
      subst i
      exact hxv (p.getVert_length.symm.trans hi).symm
    simpa [hxu, hxv, hx, hi] using hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil
  · simp [hxu, hxv, hx, ncard_neighbors_of_not_mem_support p hx]

private theorem degree_delete_walk [Fintype V] [DecidableRel G.Adj] (p : G.Walk u v)
    [DecidableRel (G.deleteEdges p.edgeSet).Adj] (x : V) :
    (G.deleteEdges p.edgeSet).degree x + (p.toSubgraph.neighborSet x).ncard = G.degree x := by
  classical
  rw [← (G.deleteEdges p.edgeSet).ncard_neighborSet, ← G.ncard_neighborSet]
  have hset : (G.deleteEdges p.edgeSet).neighborSet x =
      G.neighborSet x \ p.toSubgraph.neighborSet x := by
    ext y
    change (G.deleteEdges p.edgeSet).Adj x y ↔ G.Adj x y ∧ ¬ p.toSubgraph.Adj x y
    rw [deleteEdges_adj, ← p.edgeSet_toSubgraph, Subgraph.mem_edgeSet]
  rw [hset]
  exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => h.adj_sub)

private theorem edge_disjoint_of_delete {p : G.Walk u v} {a b : V}
    (q : (G.deleteEdges p.edgeSet).Walk a b) :
    Disjoint p.edgeSet (q.mapLe (deleteEdges_le _)).edgeSet := by
  rw [q.edgeSet_mapLe_eq_edgeSet, Set.disjoint_left]
  intro e hp hq
  have h := q.edges_subset_edgeSet hq
  rw [edgeSet_deleteEdges] at h
  exact h.2 hp

private theorem neighbor_count_add_le_of_disjoint_edges [Fintype V] [DecidableRel G.Adj]
    {a b : V} {p : G.Walk u v} {q : G.Walk a b}
    (hdisj : Disjoint p.edgeSet q.edgeSet) {x : V} :
    (p.toSubgraph.neighborSet x).ncard + (q.toSubgraph.neighborSet x).ncard ≤ G.degree x := by
  have hn : Disjoint (p.toSubgraph.neighborSet x) (q.toSubgraph.neighborSet x) := by
    rw [Set.disjoint_left]
    intro y hp hq
    exact Set.disjoint_left.mp hdisj
      (p.edgeSet_toSubgraph ▸ p.toSubgraph.mem_edgeSet.mpr hp)
      (q.edgeSet_toSubgraph ▸ q.toSubgraph.mem_edgeSet.mpr hq)
  rw [← Set.ncard_union_eq hn, ← G.ncard_neighborSet]
  exact Set.ncard_le_ncard (Set.union_subset (fun _ h => h.adj_sub) (fun _ h => h.adj_sub))

private theorem edges_cover_of_delete_eq_bot {A B : Set (Sym2 V)}
    (hA : A ⊆ G.edgeSet) (hB : B ⊆ (G.deleteEdges A).edgeSet)
    (h : (G.deleteEdges A).deleteEdges B = ⊥) : A ∪ B = G.edgeSet := by
  apply Set.Subset.antisymm
  · exact Set.union_subset hA (hB.trans (edgeSet_mono (deleteEdges_le _)))
  · intro e he
    by_contra hn
    have hd : e ∈ ((G.deleteEdges A).deleteEdges B).edgeSet := by
      rw [edgeSet_deleteEdges, edgeSet_deleteEdges]
      exact ⟨⟨he, fun ha => hn (Or.inl ha)⟩, fun hb => hn (Or.inr hb)⟩
    simp [h] at hd

private theorem delete_eq_bot_of_degrees [Fintype V] [DecidableRel R.Adj] [DecidableRel G.Adj]
    (hRG : R ≤ G) (hG : G.Connected)
    (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    (hdegrees : ∀ x, R.degree x = 0 ∨ R.degree x = 2)
    (hu0 : R.degree u = 0) (hv0 : R.degree v = 0) : R = ⊥ := by
  classical
  apply le_antisymm ?_ bot_le
  intro x y hxy
  have hx := (R.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩
  obtain ⟨z, p, hp⟩ := cycle_of_zero_or_two hdegrees hx
  let q := p.mapLe hRG
  have hq : q.IsCycle := hp.mapLe hRG
  obtain ⟨b, hb, hbdeg⟩ := MostafaLeafless.cycle_meets_branch G hG ⟨u, by omega⟩ hq
  have hbranch : b = u ∨ b = v := by
    by_contra! hn
    have := htwo b hn.1 hn.2
    omega
  have hbR : b ∈ p.support := by simpa [q, Walk.support_mapLe_eq_support] using hb
  have hle := Set.ncard_le_ncard
    (show p.toSubgraph.neighborSet b ⊆ R.neighborSet b from fun _ h => h.adj_sub)
  rw [hp.ncard_neighborSet_toSubgraph_eq_two hbR, R.ncard_neighborSet] at hle
  rcases hbranch with rfl | rfl <;> omega

private theorem split_cycle [DecidableEq V] (huv : u ≠ v) {c : G.Walk u u}
    (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ p q : G.Walk u v, p.IsPath ∧ q.IsPath ∧
      (∀ x, x ∈ p.support → x ∈ q.support → x = u ∨ x = v) ∧
      (∀ x, x ∈ p.support ∨ x ∈ q.support ↔ x ∈ c.support) ∧
      Disjoint p.edgeSet q.edgeSet ∧ p.edgeSet ∪ q.edgeSet = c.edgeSet := by
  let p := c.takeUntil v hv
  let r := c.dropUntil v hv
  have hpr : p.append r = c := c.take_spec hv
  have hpc : (p.append r).IsCycle := hpr ▸ hc
  have hp : p.IsPath := hc.isPath_takeUntil hv
  have hr : r.IsPath := hpc.isPath_of_append_right (Walk.not_nil_of_ne huv)
  refine ⟨p, r.reverse, hp, hr.reverse, ?_, ?_, ?_, ?_⟩
  · intro x hx hx'
    rw [Walk.support_reverse, List.mem_reverse] at hx'
    by_contra! hn
    have hnodup := hpc.support_nodup
    rw [Walk.tail_support_append, List.nodup_append'] at hnodup
    have mem_tail {a b : V} (q : G.Walk a b) (h : x ∈ q.support) (hne : x ≠ a) :
        x ∈ q.support.tail := by
      rw [← q.cons_tail_support, List.mem_cons] at h
      exact h.resolve_left hne
    exact hnodup.2.2 (mem_tail p hx hn.1) (mem_tail r hx' hn.2)
  · intro x
    rw [Walk.support_reverse, List.mem_reverse, ← hpr, Walk.mem_support_append_iff]
  · rw [Walk.edgeSet_reverse, Set.disjoint_left]
    exact hc.isTrail.disjoint_edges_takeUntil_dropUntil hv
  · rw [Walk.edgeSet_reverse, ← Walk.edgeSet_append, hpr]

/-- Two vertex-disjoint cycles joined at their respective base vertices by a
path. The cycles and the path partition the graph's edge set. -/
def AttachedCycles (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ (c : G.Walk u u) (d : G.Walk v v) (p : G.Path u v),
    c.IsCycle ∧ d.IsCycle ∧
    (∀ x, x ∈ c.support → x ∉ d.support) ∧
    (∀ x, x ∈ c.support → x ∈ p.val.support → x = u) ∧
    (∀ x, x ∈ d.support → x ∈ p.val.support → x = v) ∧
    Disjoint c.edgeSet d.edgeSet ∧ Disjoint c.edgeSet p.val.edgeSet ∧
    Disjoint d.edgeSet p.val.edgeSet ∧ c.edgeSet ∪ d.edgeSet ∪ p.val.edgeSet = G.edgeSet

/-- Three native paths with common endpoints, pairwise disjoint interiors, and
pairwise disjoint edge sets that partition the graph's edge set. -/
def ThetaPaths (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p q r : G.Path u v,
    (∀ x, x ∈ p.val.support → x ∈ q.val.support → x = u ∨ x = v) ∧
    (∀ x, x ∈ p.val.support → x ∈ r.val.support → x = u ∨ x = v) ∧
    (∀ x, x ∈ q.val.support → x ∈ r.val.support → x = u ∨ x = v) ∧
    Disjoint p.val.edgeSet q.val.edgeSet ∧ Disjoint p.val.edgeSet r.val.edgeSet ∧
    Disjoint q.val.edgeSet r.val.edgeSet ∧ p.val.edgeSet ∪ q.val.edgeSet ∪ r.val.edgeSet = G.edgeSet

private theorem attachedCycles_swap (h : AttachedCycles G v u) : AttachedCycles G u v := by
  obtain ⟨c, d, ⟨p, hp⟩, hc, hd, hcd, hcp, hdp, hcdE, hcpE, hdpE, he⟩ := h
  refine ⟨d, c, ⟨p.reverse, hp.reverse⟩, hd, hc, fun x hx hx' => hcd x hx' hx, ?_, ?_,
    hcdE.symm, ?_, ?_, ?_⟩
  · simpa only [Walk.support_reverse, List.mem_reverse] using hdp
  · simpa only [Walk.support_reverse, List.mem_reverse] using hcp
  · simpa using hdpE
  · simpa using hcpE
  · simpa only [Walk.edgeSet_reverse, Set.union_comm d.edgeSet c.edgeSet] using he

private theorem thetaPaths_swap (h : ThetaPaths G v u) : ThetaPaths G u v := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, hpq, hpr, hqr, hpqE, hprE, hqrE, he⟩ := h
  refine ⟨⟨p.reverse, hp.reverse⟩, ⟨q.reverse, hq.reverse⟩, ⟨r.reverse, hr.reverse⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Walk.support_reverse, List.mem_reverse, or_comm] using hpq
  · simpa only [Walk.support_reverse, List.mem_reverse, or_comm] using hpr
  · simpa only [Walk.support_reverse, List.mem_reverse, or_comm] using hqr
  · simpa using hpqE
  · simpa using hprE
  · simpa using hqrE
  · simpa using he

/-- Classify the graph relative to a specified cycle based at one of the branches. -/
theorem classify_of_cycle [Fintype V] [DecidableRel G.Adj] (hG : G.Connected)
    (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2)
    {c : G.Walk u u} (hc : c.IsCycle) :
    (v ∈ c.support → ThetaPaths G u v) ∧ (v ∉ c.support → AttachedCycles G u v) := by
  classical
  let R := G.deleteEdges c.edgeSet
  have hdegR (x : V) : R.degree x = G.degree x - (if x ∈ c.support then 2 else 0) := by
    have hh := degree_delete_walk c x
    change R.degree x + _ = _ at hh
    by_cases hx : x ∈ c.support
    · rw [hc.ncard_neighborSet_toSubgraph_eq_two hx] at hh
      simp only [ite_eq_left hx]
      omega
    · rw [ncard_neighbors_of_not_mem_support c hx] at hh
      simpa [hx] using hh
  have huR : R.degree u = 1 := by simp [hdegR, hu, c.start_mem_support]
  have hvR : R.degree v = if v ∈ c.support then 1 else 3 := by
    rw [hdegR, hv]
    split <;> decide
  have hreach : R.Reachable u v := by
    apply reachable_of_two_odd
    · simp [huR]
    · intro x hx
      by_contra! hn
      rw [hdegR, htwo x hn.1 hn.2] at hx
      split at hx <;> simp [Nat.odd_iff] at hx
  obtain ⟨pR, hpR⟩ := hreach.exists_isPath
  have hRG : R ≤ G := deleteEdges_le _
  let p := pR.mapLe hRG
  have hp : p.IsPath := hpR.mapLe hRG
  have hpE : p.edgeSet = pR.edgeSet := pR.edgeSet_mapLe_eq_edgeSet hRG
  have hcp : Disjoint c.edgeSet p.edgeSet := edge_disjoint_of_delete pR
  have hcpMeet (x : V) (hxc : x ∈ c.support) (hxp : x ∈ p.support) : x = u ∨ x = v := by
    by_contra! hn
    have hh := neighbor_count_add_le_of_disjoint_edges hcp (x := x)
    rw [hc.ncard_neighborSet_toSubgraph_eq_two hxc, path_ncard_neighbors hp huv,
      ite_eq_right (not_or_intro hn.1 hn.2), ite_eq_left hxp, htwo x hn.1 hn.2] at hh
    omega
  let S := R.deleteEdges pR.edgeSet
  have hSR : S ≤ R := deleteEdges_le _
  have hSG : S ≤ G := hSR.trans hRG
  have hdegS (x : V) :
      S.degree x + (if x = u ∨ x = v then 1 else if x ∈ pR.support then 2 else 0) =
        R.degree x := by
    rw [← path_ncard_neighbors hpR huv x]
    exact degree_delete_walk pR x
  have huS : S.degree u = 0 := by
    have hh := hdegS u
    simp [huR] at hh
    omega
  have hvS : S.degree v = if v ∈ c.support then 0 else 2 := by
    have hh := hdegS v
    simp only [or_true, ite_true, hvR] at hh
    by_cases hvc : v ∈ c.support <;> simp [hvc] at hh ⊢ <;> omega
  have htwoS (x : V) (hxu : x ≠ u) (hxv : x ≠ v) : S.degree x = 0 ∨ S.degree x = 2 := by
    have hh := hdegS x
    rw [ite_eq_right (not_or_intro hxu hxv), hdegR, htwo x hxu hxv] at hh
    by_cases hxc : x ∈ c.support <;> by_cases hxp : x ∈ pR.support <;>
      simp only [hxc, hxp, ite_true, ite_false, Nat.reduceSub] at hh <;> omega
  have hdegreesS (x : V) : S.degree x = 0 ∨ S.degree x = 2 := by
    by_cases hxu : x = u
    · exact Or.inl (hxu ▸ huS)
    by_cases hxv : x = v
    · subst x
      rw [hvS]
      split <;> simp
    exact htwoS x hxu hxv
  constructor
  · intro hvc
    have hSbot := delete_eq_bot_of_degrees hSG hG hu hv htwo hdegreesS huS (by simp [hvS, hvc])
    have hcover : c.edgeSet ∪ p.edgeSet = G.edgeSet := by
      rw [hpE]
      exact edges_cover_of_delete_eq_bot c.edges_subset_edgeSet pR.edges_subset_edgeSet hSbot
    obtain ⟨a, b, ha, hb, hab, hSupp, habE, hcov⟩ := split_cycle huv hc hvc
    have haSub : a.edgeSet ⊆ c.edgeSet := hcov ▸ Set.subset_union_left
    have hbSub : b.edgeSet ⊆ c.edgeSet := hcov ▸ Set.subset_union_right
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨p, hp⟩, hab, ?_, ?_, habE, hcp.mono_left haSub, hcp.mono_left hbSub,
      hcov ▸ hcover⟩
    · exact fun x hxa hxp => hcpMeet x ((hSupp x).mp (Or.inl hxa)) hxp
    · exact fun x hxb hxp => hcpMeet x ((hSupp x).mp (Or.inr hxb)) hxp
  · intro hvc
    have hvS' : S.degree v = 2 := by simp [hvS, hvc]
    obtain ⟨z, d₀, hd₀⟩ := cycle_of_zero_or_two hdegreesS (by omega : 0 < S.degree v)
    let dG := d₀.mapLe hSG
    have hdG : dG.IsCycle := hd₀.mapLe hSG
    obtain ⟨b, hb, hbdeg⟩ := MostafaLeafless.cycle_meets_branch G hG ⟨u, by omega⟩ hdG
    have hbu : b ≠ u := by
      intro he
      subst b
      have hle := Set.ncard_le_ncard
        (show d₀.toSubgraph.neighborSet u ⊆ S.neighborSet u from fun _ h => h.adj_sub)
      have hmem : u ∈ d₀.support := by simpa [dG, Walk.support_mapLe_eq_support] using hb
      rw [hd₀.ncard_neighborSet_toSubgraph_eq_two hmem, S.ncard_neighborSet, huS] at hle
      omega
    have hbv : b = v := by
      by_contra hn
      have := htwo b hbu hn
      omega
    have hvd : v ∈ d₀.support := by simpa [dG, Walk.support_mapLe_eq_support, hbv] using hb
    let dS := d₀.rotate v hvd
    have hdS : dS.IsCycle := hd₀.rotate hvd
    let d := dS.mapLe hSG
    have hd : d.IsCycle := hdS.mapLe hSG
    have hdE : d.edgeSet = dS.edgeSet := dS.edgeSet_mapLe_eq_edgeSet hSG
    have hpd : Disjoint p.edgeSet d.edgeSet := by
      rw [hpE, hdE]
      simpa only [Walk.edgeSet_mapLe_eq_edgeSet] using edge_disjoint_of_delete dS
    have hcd : Disjoint c.edgeSet d.edgeSet := by
      rw [hdE, Set.disjoint_left]
      intro e hec hed
      have he : e ∈ R.edgeSet := edgeSet_mono hSR (dS.edges_subset_edgeSet hed)
      rw [edgeSet_deleteEdges] at he
      exact he.2 hec
    have hcdMeet (x : V) (hxc : x ∈ c.support) (hxd : x ∈ d.support) : False := by
      have hh := neighbor_count_add_le_of_disjoint_edges hcd (x := x)
      rw [hc.ncard_neighborSet_toSubgraph_eq_two hxc, hd.ncard_neighborSet_toSubgraph_eq_two hxd] at hh
      by_cases hxu : x = u
      · subst x
        omega
      have hxv : x ≠ v := fun h => hvc (h ▸ hxc)
      have := htwo x hxu hxv
      omega
    have hdpMeet (x : V) (hxd : x ∈ d.support) (hxp : x ∈ p.support) : x = v := by
      by_contra hxv
      have hxu : x ≠ u := by
        intro h
        subst x
        exact hcdMeet u c.start_mem_support hxd
      have hh := neighbor_count_add_le_of_disjoint_edges hpd (x := x)
      rw [hd.ncard_neighborSet_toSubgraph_eq_two hxd, path_ncard_neighbors hp huv,
        ite_eq_right (not_or_intro hxu hxv), ite_eq_left hxp, htwo x hxu hxv] at hh
      omega
    have hdegT (x : V) :
        (S.deleteEdges dS.edgeSet).degree x = 0 ∨ (S.deleteEdges dS.edgeSet).degree x = 2 := by
      have hh := degree_delete_walk dS x
      have hh' := hdegreesS x
      by_cases hx : x ∈ dS.support
      · rw [hdS.ncard_neighborSet_toSubgraph_eq_two hx] at hh
        omega
      · rw [ncard_neighbors_of_not_mem_support dS hx] at hh
        omega
    have huT : (S.deleteEdges dS.edgeSet).degree u = 0 := by
      have := degree_delete_walk dS u
      omega
    have hvT : (S.deleteEdges dS.edgeSet).degree v = 0 := by
      have hh := degree_delete_walk dS v
      rw [hdS.ncard_neighborSet_toSubgraph_eq_two dS.start_mem_support] at hh
      omega
    have hTbot := delete_eq_bot_of_degrees ((deleteEdges_le _).trans hSG) hG hu hv htwo hdegT huT hvT
    have hcovR : pR.edgeSet ∪ dS.edgeSet = R.edgeSet :=
      edges_cover_of_delete_eq_bot pR.edges_subset_edgeSet dS.edges_subset_edgeSet hTbot
    have hcov : c.edgeSet ∪ (pR.edgeSet ∪ dS.edgeSet) = G.edgeSet := by
      rw [hcovR, show R = G.deleteEdges c.edgeSet from rfl, edgeSet_deleteEdges,
        Set.union_sdiff_self]
      exact Set.union_eq_right.mpr c.edges_subset_edgeSet
    refine ⟨c, d, ⟨p, hp⟩, hc, hd, hcdMeet, ?_, hdpMeet, hcd, hcp, hpd.symm, ?_⟩
    · intro x hxc hxp
      exact (hcpMeet x hxc hxp).resolve_right (fun he => hvc (he ▸ hxc))
    · rw [hdE, hpE, Set.union_assoc, Set.union_comm dS.edgeSet pR.edgeSet]
      exact hcov

/-- Exhaustive native classification of a connected finite graph with two
degree-three vertices and degree two everywhere else. -/
theorem classify [Fintype V] [DecidableRel G.Adj] (hG : G.Connected)
    (huv : u ≠ v) (hu : G.degree u = 3) (hv : G.degree v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → G.degree x = 2) :
    AttachedCycles G u v ∨ ThetaPaths G u v := by
  classical
  have hcycle : ¬ G.IsAcyclic := by
    intro hacyclic
    let : Nontrivial V := ⟨⟨u, v, huv⟩⟩
    obtain ⟨x, hx⟩ := (show G.IsTree from ⟨hG, hacyclic⟩).exists_vert_degree_one_of_nontrivial
    by_cases hxu : x = u
    · subst x
      omega
    by_cases hxv : x = v
    · subst x
      omega
    have := htwo x hxu hxv
    omega
  obtain ⟨z, c, hc⟩ : ∃ (z : V) (c : G.Walk z z), c.IsCycle := by
    simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hcycle
  obtain ⟨b, hb, hbdeg⟩ := MostafaLeafless.cycle_meets_branch G hG ⟨u, by omega⟩ hc
  have hb' : b = u ∨ b = v := by
    by_contra! hn
    have := htwo b hn.1 hn.2
    omega
  rcases hb' with hbu | hbv
  · subst b
    let p := c.rotate u hb
    have h := classify_of_cycle hG huv hu hv htwo (hc.rotate hb)
    by_cases hvp : v ∈ p.support
    · exact Or.inr (h.1 hvp)
    · exact Or.inl (h.2 hvp)
  · subst b
    let p := c.rotate v hb
    have h := classify_of_cycle hG huv.symm hv hu (fun x hxv hxu => htwo x hxu hxv) (hc.rotate hb)
    by_cases hup : u ∈ p.support
    · exact Or.inr (thetaPaths_swap (h.1 hup))
    · exact Or.inl (attachedCycles_swap (h.2 hup))

end MostafaTwoBranches
