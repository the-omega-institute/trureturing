/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Reduction
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relabel each admissible graph into one of the five finite cycle sectors. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.CycleSectors

namespace DegreeFour

def relabelVertices (q : Equiv.Perm Branch) (r : Branch → Equiv.Perm Slot) :
    Equiv.Perm Vertex where
  toFun
    | .root => .root
    | .head b => .head (q b)
    | .leaf b i => .leaf (q b) (r b i)
  invFun
    | .root => .root
    | .head b => .head (q.symm b)
    | .leaf b i => .leaf (q.symm b) ((r (q.symm b)).symm i)
  left_inv u := by cases u <;> simp
  right_inv u := by cases u <;> simp

def reindex (a : Adjacency) (e : Equiv.Perm Vertex) : Adjacency := fun u v => a (e u) (e v)

theorem complete_list_perm {W : Type*} [DecidableEq W]
    {xs : List W} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) (e : Equiv.Perm W) :
    List.Perm (xs.map e) xs := by
  apply List.perm_of_nodup_nodup_toFinset_eq (hn.map e.injective) hn
  ext x
  simp [hx, e.surjective x]

theorem score_reindex (a : Adjacency) (e : Equiv.Perm Vertex) (u v : Vertex) :
    score (reindex a e) u v = score a (e u) (e v) := by
  have h := complete_list_perm Vertex.vertices_nodup Vertex.mem_vertices e
  unfold score reindex
  congr 1
  rw [← h.countP_eq (fun w => a (e u) w && a (e v) w), List.countP_map]
  rfl

theorem row_reindex (a : Adjacency) (e : Equiv.Perm Vertex)
    (h : ∀ u, ExactRow a u) : ∀ u, ExactRow (reindex a e) u := by
  intro u
  rcases h (e u) with hu | ⟨o,r,ho,hr,h0,h2,hrest⟩
  · exact Or.inl (fun v hv => (score_reindex a e u v).trans
      (hu (e v) (fun he => hv (e.injective he))))
  · refine Or.inr ⟨e.symm o, e.symm r, ?_, ?_, ?_, ?_, ?_⟩
    · intro he; exact ho (by simpa using congrArg e he)
    · intro he; exact hr (by simpa using congrArg e he)
    · simpa [score_reindex] using h0
    · simpa [score_reindex] using h2
    · intro v hv hvo hvr
      rw [score_reindex]
      apply hrest
      · exact fun he => hv (e.injective he)
      · exact fun he => hvo (by simpa using congrArg e.symm he)
      · exact fun he => hvr (by simpa using congrArg e.symm he)

theorem tree_reindex {a : Adjacency} (ht : LabelledTree a)
    (q : Equiv.Perm Branch) (r : Branch → Equiv.Perm Slot) :
    LabelledTree (reindex a (relabelVertices q r)) := by
  refine ⟨fun _ _ => ht.1 _ _, ?_, ?_, ?_⟩
  · intro v
    cases v with
    | root => exact ht.2.1 .root
    | head b => exact ht.2.1 (.head (q b))
    | leaf b i => exact ht.2.1 (.leaf (q b) (r b i))
  · intro b v
    cases v with
    | root => exact ht.2.2.1 (q b) .root
    | head c => exact ht.2.2.1 (q b) (.head (q c))
    | leaf c i =>
      change a (.head (q b)) (.leaf (q c) (r c i)) = (b == c)
      rw [ht.2.2.1 (q b) (.leaf (q c) (r c i))]
      change (q b == q c) = (b == c)
      by_cases he : b = c
      · simp [he]
      · rw [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr (fun eq => he (q.injective eq))]
  · intro b i j
    exact ht.2.2.2 (q b) (r b i) (r b j)

theorem compatible_reindex (a : Adjacency)
    (q : Equiv.Perm Branch) (r : Branch → Equiv.Perm Slot) (b c : Branch) (i : Slot) :
    compatible (reindex a (relabelVertices q r)) b i c = compatible a (q b) (r b i) (q c) := by
  have hp := complete_list_perm (by decide : (List.finRange 3).Nodup) List.mem_finRange (r c)
  unfold compatible
  rw [← hp.countP_eq (fun j => a (.leaf (q b) (r b i)) (.leaf (q c) j)), List.countP_map]
  rfl

theorem graph_reduces_to_sector [Fintype V] {a : Adj V} {root : V}
    (h : GraphConditions V a root) :
    ∃ (e : Vertex ≃ V) (s : Fin 5) (arcs : List PlacedArc), e .root = root ∧
      arcs ∈ place (sector s) ∧
      LabelledTree (fun x y => a (e x) (e y)) ∧
      (∀ b i c, b ≠ c → compatible (fun x y => a (e x) (e y)) b i c = labelledMargin arcs b i c) ∧
      ∀ u, ExactRow (fun x y => a (e x) (e y)) u := by
  classical
  obtain ⟨e, he, ht, hr⟩ := graph_has_labelled_tree h
  let lab : Adjacency := fun x y => a (e x) (e y)
  have hd : DegreeFour lab := degree_relabel e a h.regular
  obtain ⟨s, arcs, ha, q, r, hm⟩ := all_margin_sectors
    (leaf_profile ht hr hd) (head_profile ht hr)
  refine ⟨(relabelVertices q r).trans e, s, arcs, he, ha, tree_reindex ht q r, ?_,
    row_reindex lab _ hr⟩
  intro b i c hn
  change compatible (reindex lab (relabelVertices q r)) b i c = labelledMargin arcs b i c
  rw [compatible_reindex]
  exact hm b i c hn

end DegreeFour
