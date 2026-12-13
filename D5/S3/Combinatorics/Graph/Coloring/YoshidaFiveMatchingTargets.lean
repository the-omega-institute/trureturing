/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaFiveMatchingTargets
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaFiveMatchingTargets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Copy]
   utility: none
   digest: The five-edge matching slice of the six-edge target Ramsey census. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey

/-! Exact Ramsey thresholds for isolate-free six-edge graphs containing five disjoint edges. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey

open SimpleGraph Set

variable {U V W : Type*}

private def sumCopies {G : SimpleGraph V} {P : SimpleGraph U} {Q : SimpleGraph W}
    (f : Copy P G) (g : Copy Q G) (h : ∀ i j, f i ≠ g j) : Copy (P ⊕g Q) G where
  toHom := ⟨Sum.elim f g, by
    rintro (a | a) (b | b) hab
    · exact f.toHom.map_adj (sum_adj_inl.mp hab)
    · cases hab
    · cases hab
    · exact g.toHom.map_adj (sum_adj_inr.mp hab)⟩
  injective' := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (f.injective he)
    · exact (h a b he).elim
    · exact (h b a he.symm).elim
    · exact congrArg Sum.inr (g.injective he)

private theorem copy_of_path_and_untouched_pairs {G : SimpleGraph V} {x y : V}
    (f : Copy (matchingGraph 5) G) (w : G.Walk x y) (hw : w.IsPath)
    (used : Set (Fin 5)) (k : ℕ) (hk : k + used.ncard ≤ 5)
    (hdis : ∀ i : Fin 5, ∀ b : Bool, i ∉ used → f (i, b) ∉ w.support) :
    (pathGraph (w.length + 1) ⊕g matchingGraph k) ⊑ G := by
  classical
  have hcard := Set.ncard_add_ncard_compl used
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  obtain ⟨e, he⟩ := vertices_in (s := usedᶜ) (show k ≤ usedᶜ.ncard by omega)
  let a : Fin k × Bool ↪ V := ⟨fun z => f (e z.1, z.2), by
    intro i j h
    have h' := f.injective h
    exact Prod.ext (e.injective (congrArg (fun z : Fin 5 × Bool => z.1) h'))
      (congrArg (fun z : Fin 5 × Bool => z.2) h')⟩
  let m := copyOfPairs a (fun i => f.toHom.map_adj (show (matchingGraph 5).Adj
    (e i, false) (e i, true) from ⟨rfl, Bool.false_ne_true⟩))
  refine ⟨sumCopies hw.pathGraphCopy m (fun i j h => ?_)⟩
  apply hdis (e j.1) j.2 (he j.1)
  have hi : hw.pathGraphCopy i ∈ w.support :=
    w.mem_verts_toSubgraph.mp (hw.pathGraphIsoToSubgraph i).property
  exact h ▸ hi

private theorem iso_of_all_edges [Finite V] {G : SimpleGraph V} {H : SimpleGraph U}
    (hG : ∀ x, ∃ y, G.Adj x y) (hcard : H.edgeSet.ncard = G.edgeSet.ncard)
    (f : Copy H G) : Nonempty (G ≃g H) := by
  have he : f.toSubgraph.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le f.toSubgraph.edgeSet_subset (by rw [copy_edgeCount, hcard])
  have hv : f.toSubgraph.IsSpanning := by
    intro x
    obtain ⟨y, hxy⟩ := hG x
    have hp : s(x, y) ∈ f.toSubgraph.edgeSet := he.symm ▸ hxy
    exact f.toSubgraph.edge_vert hp
  have hg : f.toSubgraph.spanningCoe = G := by
    ext x y
    change s(x, y) ∈ f.toSubgraph.edgeSet ↔ s(x, y) ∈ G.edgeSet
    rw [he]
  have e := (f.toSubgraph.spanningCoeEquivCoeOfSpanning hv).trans f.isoToSubgraph.symm
  rw [hg] at e
  exact ⟨e⟩

private theorem other_end {G : SimpleGraph V} (f : Copy (matchingGraph 5) G)
    (i : Fin 5) (b : Bool) :
    G.Adj (f (i, !b)) (f (i, b)) :=
  f.toHom.map_adj ⟨rfl, by cases b <;> simp⟩

private theorem distinct_label {G : SimpleGraph V} (f : Copy (matchingGraph 5) G)
    {i j : Fin 5} {b c : Bool} (h : i ≠ j) : f (i, b) ≠ f (j, c) :=
  fun e => h (congrArg (fun z : Fin 5 × Bool => z.1) (f.injective e))

private theorem touched_pair_ne {G : SimpleGraph V} (f : Copy (matchingGraph 5) G)
    {i j : Fin 5} {b c : Bool} (hadj : G.Adj (f (i, b)) (f (j, c)))
    (hextra : s(f (i, b), f (j, c)) ∉ f.toSubgraph.edgeSet) : i ≠ j := by
  intro e
  subst j
  have hbc : b ≠ c := by
    rintro rfl
    exact hadj.ne rfl
  exact hextra ⟨(i, b), (i, c), ⟨rfl, hbc⟩, rfl, rfl⟩

private theorem classify_by_extra_edge {G : SimpleGraph V}
    (f : Copy (matchingGraph 5) G) {x y : V} (hxy : G.Adj x y)
    (he : s(x, y) ∉ f.toSubgraph.edgeSet) :
    (matchingGraph 6) ⊑ G ∨ pathThreeFourEdges ⊑ G ∨ pathFourThreeEdges ⊑ G := by
  classical
  by_cases hx : x ∈ Set.range f
  · obtain ⟨⟨i, b⟩, rfl⟩ := hx
    by_cases hy : y ∈ Set.range f
    · obtain ⟨⟨j, c⟩, rfl⟩ := hy
      have hij := touched_pair_ne f hxy he
      let w : G.Walk (f (i, !b)) (f (j, !c)) :=
        .cons (other_end f i b) (.cons hxy (.cons (other_end f j c).symm .nil))
      have hw : w.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [w, (other_end f i b).ne, (other_end f j c).ne.symm,
          distinct_label f hij]
      right
      right
      refine copy_of_path_and_untouched_pairs f w hw {i, j} 3
        (by rw [Set.ncard_pair hij]) ?_
      intro l d hl
      have hli : l ≠ i := fun h => hl (Or.inl h)
      have hlj : l ≠ j := fun h => hl (Or.inr h)
      simp [w, distinct_label f hli, distinct_label f hlj]
    · let w : G.Walk (f (i, !b)) y := .cons (other_end f i b) (.cons hxy .nil)
      have hy' (p : Fin 5 × Bool) : f p ≠ y := fun h => hy ⟨p, h⟩
      have hw : w.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [w, (other_end f i b).ne, hy']
      right
      left
      refine copy_of_path_and_untouched_pairs f w hw {i} 4 (by simp) ?_
      intro l d hl
      simp [w, distinct_label f hl, hy']
  · by_cases hy : y ∈ Set.range f
    · obtain ⟨⟨i, b⟩, rfl⟩ := hy
      let w : G.Walk (f (i, !b)) x := .cons (other_end f i b) (.cons hxy.symm .nil)
      have hx' (p : Fin 5 × Bool) : f p ≠ x := fun h => hx ⟨p, h⟩
      have hw : w.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [w, (other_end f i b).ne, hx']
      right
      left
      refine copy_of_path_and_untouched_pairs f w hw {i} 4 (by simp) ?_
      intro l d hl
      simp [w, distinct_label f hl, hx']
    · left
      let e := prependPair f.toEmbedding hxy.ne (fun i h => hx ⟨i, h⟩) (fun i h => hy ⟨i, h⟩)
      refine ⟨copyOfPairs e (fun i => ?_)⟩
      refine Fin.cases hxy (fun j => ?_) i
      exact f.toHom.map_adj ⟨rfl, Bool.false_ne_true⟩

/-- An isolate-free graph of size six with a five-edge matching is isomorphic to one of three targets. -/
theorem fiveMatching_classification [Finite V] (G : SimpleGraph V)
    (hG : ∀ x, ∃ y, G.Adj x y) (hsize : G.edgeSet.ncard = 6) (hmatch : matchingGraph 5 ⊑ G) :
    Nonempty (G ≃g pathFourThreeEdges) ∨ Nonempty (G ≃g pathThreeFourEdges) ∨
      Nonempty (G ≃g matchingGraph 6) := by
  obtain ⟨f⟩ := hmatch
  have hc : f.toSubgraph.edgeSet.ncard = 5 := (copy_edgeCount f).trans (matching_edgeCount 5)
  obtain ⟨edge, ha, hb⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show f.toSubgraph.edgeSet.ncard < G.edgeSet.ncard by omega)
  obtain ⟨x, y⟩ := edge
  rcases classify_by_extra_edge f (show G.Adj x y from ha) hb with h | h | h
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inr (iso_of_all_edges hG ((matching_edgeCount 6).trans hsize.symm) g))
  · obtain ⟨g⟩ := h
    right
    left
    apply iso_of_all_edges hG _ g
    rw [pathThreeFourEdges, sum_edgeCount, path_edgeCount, matching_edgeCount, hsize]
  · obtain ⟨g⟩ := h
    left
    apply iso_of_all_edges hG _ g
    rw [pathFourThreeEdges, sum_edgeCount, path_edgeCount, matching_edgeCount, hsize]

private theorem exact_transport {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n : ℕ}
    (h : IsLeast {t | 0 < t ∧ OrdinaryForces H t} n ∧ IsLeast {t | 0 < t ∧ TargetForces H t} n) :
    IsLeast {t | 0 < t ∧ OrdinaryForces G t} n ∧ IsLeast {t | 0 < t ∧ TargetForces G t} n := by
  have h₁ : {t | 0 < t ∧ OrdinaryForces G t} = {t | 0 < t ∧ OrdinaryForces H t} :=
    Set.ext fun t => and_congr_right fun _ => (forces_congr e t).1
  have h₂ : {t | 0 < t ∧ TargetForces G t} = {t | 0 < t ∧ TargetForces H t} :=
    Set.ext fun t => and_congr_right fun _ => (forces_congr e t).2
  rwa [h₁, h₂]

/-- In this census slice both Ramsey numbers are equal, with value determined by the order. -/
theorem fiveMatching_exact_by_order [Finite V] (G : SimpleGraph V)
    (hG : ∀ x, ∃ y, G.Adj x y) (hsize : G.edgeSet.ncard = 6) (hmatch : matchingGraph 5 ⊑ G) :
    ∃ n, (Nat.card V = 10 ∧ n = 14 ∨ Nat.card V = 11 ∧ n = 15 ∨ Nat.card V = 12 ∧ n = 17) ∧
      IsLeast {t | 0 < t ∧ OrdinaryForces G t} n ∧ IsLeast {t | 0 < t ∧ TargetForces G t} n := by
  rcases fiveMatching_classification G hG hsize hmatch with h | h | h
  · obtain ⟨e⟩ := h
    refine ⟨14, Or.inl ⟨?_, rfl⟩, exact_transport e pathFourThreeEdges_exact⟩
    exact (Nat.card_congr e.toEquiv).trans (by simp)
  · obtain ⟨e⟩ := h
    refine ⟨15, Or.inr (Or.inl ⟨?_, rfl⟩), exact_transport e pathThreeFourEdges_exact⟩
    exact (Nat.card_congr e.toEquiv).trans (by simp)
  · obtain ⟨e⟩ := h
    refine ⟨17, Or.inr (Or.inr ⟨?_, rfl⟩), exact_transport e sixMatching_exact⟩
    exact (Nat.card_congr e.toEquiv).trans (by simp)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
