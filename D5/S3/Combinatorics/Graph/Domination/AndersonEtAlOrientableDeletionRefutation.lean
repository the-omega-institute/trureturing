/- GID: D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.claim; result=D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.result; claim=D5/S3/Combinatorics/Graph/Domination/AndersonEtAlOrientableDeletionRefutation.claim
   digest: A triangle and square sharing a vertex refute the upper orientable total domination deletion bound. -/

import D5.S3.Combinatorics.Graph.Coloring.OrientationCoefficients

/-!
The claim is Conjecture 2.7 of Anderson, Dravec, Johnston and Kuenzel,
*Orientable total domination in graphs*, arXiv:2311.16307v1.
The five-vertex value is the triangle-with-two-leaves case of their Proposition 2.3.
The six-vertex value also follows from family F₃ in Blázsik and Nagy,
arXiv:2411.04560v1, Theorem 1.3. The Lean proof computes both values.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.AndersonEtAlOrientableDeletionRefutation

open D5.S3.Combinatorics.Graph.Coloring.OrientationCoefficients (Orientation)

variable {V : Type*}

/-- Each edge has exactly one direction and every arc lies over an edge. -/
def IsOrientation (G : SimpleGraph V) (arc : V → V → Prop) : Prop :=
  ∃ o : Orientation G, o.arc = arc

/-- A valid orientation gives each vertex an in-neighbor. -/
def IsValid (arc : V → V → Prop) : Prop :=
  ∀ v, ∃ u, arc u v

/-- Every vertex, including each member of the set, has an in-neighbor in the set. -/
def TotalDominates (arc : V → V → Prop) (S : Set V) : Prop :=
  ∀ v, ∃ u ∈ S, arc u v

/-- The minimum size of a total dominating set when the orientation is valid. -/
noncomputable def totalDomination (arc : V → V → Prop) : ℕ :=
  sInf {n | ∃ S : Set V, TotalDominates arc S ∧ S.ncard = n}

/-- The supremum of the minimum sizes over all valid orientations of a finite graph. -/
noncomputable def upperTotalDomination (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ arc : V → V → Prop, IsOrientation G arc ∧ IsValid arc ∧ totalDomination arc = n}

/-- Conjecture 2.7 applies when the graph and its induced deletion are connected and cyclic. -/
def claim : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (v : V),
    let H := G.induce {u | u ≠ v}
    G.Connected → ¬ G.IsAcyclic → H.Connected → ¬ H.IsAcyclic →
      upperTotalDomination G ≤ upperTotalDomination H + 1

section

/-- A finite list of representatives has one ordered pair for each unordered edge. -/
private def Represents (G : SimpleGraph V) (edges : Finset (V × V)) : Prop :=
  (∀ u v, G.Adj u v ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges) ∧
    ∀ u v, (u, v) ∈ edges → (v, u) ∉ edges

/-- Membership in `forward` is the Boolean direction choice on a represented edge. -/
private def arcs (edges forward : Finset (V × V)) (u v : V) : Prop :=
  ((u, v) ∈ edges ∧ (u, v) ∈ forward) ∨ ((v, u) ∈ edges ∧ (v, u) ∉ forward)

private theorem arcs_isOrientation {G : SimpleGraph V} {edges : Finset (V × V)}
    (he : Represents G edges) (forward : Finset (V × V)) :
    IsOrientation G (arcs edges forward) := by
  refine ⟨⟨arcs edges forward, ?_, ?_⟩, rfl⟩
  · intro u v
    rw [he.1 u v]
    unfold arcs
    tauto
  · intro u v
    have h := he.2 u v
    unfold arcs
    tauto

private theorem exists_forward {G : SimpleGraph V} {edges : Finset (V × V)}
    (he : Represents G edges) {arc : V → V → Prop} (ho : IsOrientation G arc) :
    ∃ forward ∈ edges.powerset, arcs edges forward = arc := by
  classical
  obtain ⟨o, rfl⟩ := ho
  refine ⟨edges.filter (fun e => o.arc e.1 e.2), Finset.mem_powerset.mpr (Finset.filter_subset _ _),
    ?_⟩
  funext u v
  apply propext
  simp only [arcs, Finset.mem_filter]
  have he' := (he.1 u v).symm.trans (o.edge_iff u v)
  have ho' := @o.asymm v u
  tauto

variable [DecidableEq V]

private instance (edges forward : Finset (V × V)) : DecidableRel (arcs edges forward) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

variable [Fintype V]

private instance (arc : V → V → Prop) [DecidableRel arc] : Decidable (IsValid arc) := by
  unfold IsValid
  infer_instance

private instance (arc : V → V → Prop) [DecidableRel arc] (S : Finset V) :
    Decidable (TotalDominates arc (S : Set V)) := by
  simp only [TotalDominates, Finset.mem_coe]
  infer_instance

private def candidateSizes (arc : V → V → Prop) [DecidableRel arc] : Finset ℕ :=
  (Finset.univ.powerset.filter (fun S : Finset V => TotalDominates arc (S : Set V))).image
    Finset.card

omit [DecidableEq V] in
private theorem mem_candidateSizes {arc : V → V → Prop} [DecidableRel arc] {n : ℕ} :
    n ∈ candidateSizes arc ↔ ∃ S : Set V, TotalDominates arc S ∧ S.ncard = n := by
  simp only [candidateSizes, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, hS, Set.ncard_coe_finset S⟩
  · rintro ⟨S, hS, hn⟩
    let hfinite := Set.toFinite S
    have hcard := (Set.ncard_eq_toFinset_card S hfinite).symm.trans hn
    exact ⟨hfinite.toFinset, by simpa using hS, hcard⟩

omit [DecidableEq V] [Fintype V] in
private theorem univ_dominates {arc : V → V → Prop} (h : IsValid arc) :
    TotalDominates arc Set.univ := by
  intro v
  obtain ⟨u, hu⟩ := h v
  exact ⟨u, Set.mem_univ u, hu⟩

omit [DecidableEq V] in
private theorem sizes_nonempty {arc : V → V → Prop} [DecidableRel arc] (h : IsValid arc) :
    (candidateSizes arc).Nonempty :=
  ⟨Fintype.card V, mem_candidateSizes.mpr
    ⟨Set.univ, univ_dominates h, by rw [Set.ncard_univ, Nat.card_eq_fintype_card]⟩⟩

omit [DecidableEq V] in
private theorem min_sizes_eq {arc : V → V → Prop} [DecidableRel arc] (h : IsValid arc) :
    (candidateSizes arc).min' (sizes_nonempty h) = totalDomination arc := by
  have hs : {n | ∃ S : Set V, TotalDominates arc S ∧ S.ncard = n}.Nonempty :=
    (sizes_nonempty h).imp (fun _ hn => mem_candidateSizes.mp hn)
  exact le_antisymm
    (Finset.min'_le _ _ (mem_candidateSizes.mpr (Nat.sInf_mem hs)))
    (Nat.sInf_le (mem_candidateSizes.mp (Finset.min'_mem _ _)))

/-- Enumerate direction subsets and take the largest minimum among valid orientations. -/
private def finiteUpper (edges : Finset (V × V)) : ℕ :=
  edges.powerset.sup fun forward =>
    if h : IsValid (arcs edges forward) then
      (candidateSizes (arcs edges forward)).min' (sizes_nonempty h)
    else 0

private theorem finiteUpper_eq {G : SimpleGraph V} {edges : Finset (V × V)}
    (he : Represents G edges) : finiteUpper edges = upperTotalDomination G := by
  let sizes : Set ℕ :=
    {n | ∃ arc : V → V → Prop, IsOrientation G arc ∧ IsValid arc ∧ totalDomination arc = n}
  have hb : BddAbove sizes := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨arc, _, hv, rfl⟩
    exact Nat.sInf_le
      ⟨Set.univ, univ_dominates hv, by rw [Set.ncard_univ, Nat.card_eq_fintype_card]⟩
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro forward _
    split
    · rename_i h
      rw [min_sizes_eq h]
      exact le_csSup hb ⟨arcs edges forward, arcs_isOrientation he forward, h, rfl⟩
    · exact Nat.zero_le _
  · change sSup sizes ≤ finiteUpper edges
    apply csSup_le'
    rintro n ⟨arc, ho, hv, rfl⟩
    obtain ⟨forward, hf, rfl⟩ := exists_forward he ho
    apply Finset.le_sup_of_le hf
    rw [dite_eq_left hv, min_sizes_eq hv]

end

/-- Reference directions follow the triangle `0,1,2,0` and square `0,3,5,4,0`. -/
def edges : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (1, 2), (2, 0), (0, 3), (3, 5), (5, 4), (4, 0)}

/-- The simple graph on the union of the two cycles. -/
def graph : SimpleGraph (Fin 6) where
  Adj u v := (u, v) ∈ edges ∨ (v, u) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide +kernel⟩

/-- The vertex opposite the common vertex in the square. -/
def removed : Fin 6 := 5

/-- The actual induced deletion. Its remaining labels are zero through four. -/
def deletion := graph.induce {v | v ≠ removed}

private abbrev Remaining := {v : Fin 6 // v ≠ removed}

private instance remainingFintype : Fintype Remaining :=
  Fintype.ofFinset (Finset.univ.erase removed) (by
    intro x
    change x ∈ Finset.univ.erase removed ↔ x ≠ removed
    simp)

private def kept (v : Fin 5) : Remaining :=
  ⟨v.castSucc, Fin.ne_of_lt (Fin.castSucc_lt_last v)⟩

private def deletionEdges : Finset (Remaining × Remaining) :=
  {(kept 0, kept 1), (kept 1, kept 2), (kept 2, kept 0), (kept 0, kept 3), (kept 4, kept 0)}

private instance (u v : Fin 6) : Decidable (graph.Adj u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance (u v : Remaining) : Decidable (deletion.Adj u v) :=
  inferInstanceAs (Decidable (graph.Adj u.val v.val))

private theorem graph_represents : Represents graph edges := by
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  decide +kernel

private theorem deletion_represents : Represents deletion deletionEdges := by
  unfold Represents
  decide +kernel

private theorem graph_connected : graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable graph).mpr
  refine ⟨0, ?_⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact (show graph.Adj 0 1 by decide +kernel).reachable
  · exact (show graph.Adj 0 2 by decide +kernel).reachable
  · exact (show graph.Adj 0 3 by decide +kernel).reachable
  · exact (show graph.Adj 0 4 by decide +kernel).reachable
  · exact (show graph.Adj 0 3 by decide +kernel).reachable.trans
      (show graph.Adj 3 5 by decide +kernel).reachable

private theorem deletion_connected : deletion.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable deletion).mpr
  refine ⟨kept 0, ?_⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact (show deletion.Adj (kept 0) (kept 1) by decide +kernel).reachable
  · exact (show deletion.Adj (kept 0) (kept 2) by decide +kernel).reachable
  · exact (show deletion.Adj (kept 0) (kept 3) by decide +kernel).reachable
  · exact (show deletion.Adj (kept 0) (kept 4) by decide +kernel).reachable

private theorem cyclic_of_triangle {W : Type*} {G : SimpleGraph W} {a b c : W}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : ¬ G.IsAcyclic := by
  intro h
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  apply h p
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, SimpleGraph.Walk.isPath_def]
  change [b, c, a].Nodup ∧ 3 ≤ 3
  simp [hab.ne.symm, hbc.ne, hca.ne]

private theorem graph_value : upperTotalDomination graph = 5 := by
  rw [← finiteUpper_eq graph_represents]
  decide +kernel

private theorem deletion_value : upperTotalDomination deletion = 3 := by
  rw [← finiteUpper_eq deletion_represents]
  decide +kernel

/-- The exact closed negation of Conjecture 2.7 in arXiv:2311.16307v1. -/
theorem result : ¬ claim := by
  intro h
  have hb := h (Fin 6) graph removed graph_connected
    (cyclic_of_triangle (a := 0) (b := 1) (c := 2) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    deletion_connected
    (cyclic_of_triangle (a := kept 0) (b := kept 1) (c := kept 2) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
  change upperTotalDomination graph ≤ upperTotalDomination deletion + 1 at hb
  rw [graph_value, deletion_value] at hb
  exact (by decide +kernel : ¬ 5 ≤ 3 + 1) hb

end D5.S3.Combinatorics.Graph.Domination.AndersonEtAlOrientableDeletionRefutation
