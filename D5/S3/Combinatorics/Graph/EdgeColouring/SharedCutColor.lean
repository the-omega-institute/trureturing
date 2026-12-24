/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The global shared matching and its exact incidences in the product. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.SelectedRowCuts

namespace OddDirectProductFactors

open SimpleGraph

variable {r n : ℕ} [NeZero r] [Fact (1 < n)]

private theorem selected_pair (i : Fin r) :
    (Walecki.rowEdge i (Walecki.selectedPosition r)).val = s(row i 0, row i 1) := by
  let p := Walecki.selectedPosition r
  change s(Walecki.rowCycle i p, Walecki.rowCycle i (p + 1)) =
    s(Walecki.rowCycle i (0 + p), Walecki.rowCycle i (1 + p))
  rw [zero_add, add_comm (1 : Position r)]

private theorem selected_pair_mem (i : Fin r) :
    s(row i 0, row i 1) ∈ (Walecki.antipodalMatching r).edgeSet := by
  rw [← selected_pair, Walecki.rowEdge_mem_antipodalMatching_iff]

private theorem selected_cycle_unique (a : Walecki.Row r) (ha : a ≠ none) :
    ∃! i : Fin r, a = row i 0 ∨ a = row i 1 := by
  obtain ⟨b, hb, hb_unique⟩ := Walecki.antipodalMatching_isMatching (n := r) ha
  let e : (⊤ : SimpleGraph (Walecki.Row r)).edgeSet :=
    ⟨s(a,b), (Walecki.antipodalMatching r).adj_sub hb⟩
  obtain ⟨⟨i, p⟩, hi, hi_unique⟩ := Walecki.rowEdge_existsUnique e
  have hmem : (Walecki.rowEdge i p).val ∈ (Walecki.antipodalMatching r).edgeSet := by
    rw [hi]
    exact hb
  have hp := (Walecki.rowEdge_mem_antipodalMatching_iff i p).mp hmem
  subst p
  have hie : s(row i 0, row i 1) = s(a,b) := (selected_pair i).symm.trans (congrArg Subtype.val hi)
  refine ⟨i, ?_, ?_⟩
  · exact Sym2.mem_iff.mp (hie.symm ▸ Sym2.mem_mk_left a b)
  · intro j hj
    have hpair : s(row j 0, row j 1) = s(a,b) := by
      rcases hj with ha₀ | ha₁
      · have hb' : (Walecki.antipodalMatching r).Adj a (row j 1) :=
          ha₀.symm ▸ selected_pair_mem j
        rw [← ha₀, hb_unique _ hb']
      · have hb' : (Walecki.antipodalMatching r).Adj a (row j 0) :=
          ha₁.symm ▸ (Walecki.antipodalMatching r).adj_symm (selected_pair_mem j)
        rw [← ha₁, hb_unique _ hb', Sym2.eq_swap]
    exact congrArg Prod.fst (hi_unique (j, Walecki.selectedPosition r)
      (Subtype.ext ((selected_pair j).trans hpair)))

/-- The edges receiving the shared cut color are the union of the selected product matchings. -/
def sharedCuts (hn : 5 ≤ n) (ho : Odd n) : (directProduct r n).Subgraph :=
  ⨆ i : Fin r, cutMatching hn ho i

/-- The shared color appears on exactly one incident edge off the unmatched row,
and there is no shared-color edge incident with the unmatched row. -/
theorem sharedCuts_coverage (hn : 5 ≤ n) (ho : Odd n) (x : Vertex r n) :
    ((∃! y, s(x,y) ∈ (sharedCuts hn ho).edgeSet) ↔ x.1 ≠ none) ∧
      ((¬ ∃ y, s(x,y) ∈ (sharedCuts hn ho).edgeSet) ↔ x.1 = none) := by
  have hrow (i : Fin r) (hx : x.1 = row i 0 ∨ x.1 = row i 1) : x.1 ≠ none := by
    rcases hx with h | h
    · exact h.symm ▸ (Walecki.antipodalMatching r).edge_vert (selected_pair_mem i)
    · exact h.symm ▸ (Walecki.antipodalMatching r).edge_vert
        ((Walecki.antipodalMatching r).adj_symm (selected_pair_mem i))
  change ((∃! y, (sharedCuts hn ho).Adj x y) ↔ _) ∧ ((¬ ∃ y, (sharedCuts hn ho).Adj x y) ↔ _)
  simp only [sharedCuts, Subgraph.iSup_adj]
  have support (y : Vertex r n) (hy : ∃ i, (cutMatching hn ho i).Adj x y) : x.1 ≠ none := by
    obtain ⟨i, hi⟩ := hy
    exact hrow i ((cutMatching hn ho i).edge_vert hi)
  have hcover (hx : x.1 ≠ none) : ∃! y, ∃ i, (cutMatching hn ho i).Adj x y := by
    obtain ⟨i, hi, iu⟩ := selected_cycle_unique x.1 hx
    obtain ⟨y, hy, yu⟩ := (cutMatching_coverage hn ho i x).mpr hi
    refine ⟨y, ⟨i, hy⟩, ?_⟩
    rintro z ⟨j, hj⟩
    have hji := iu j ((cutMatching hn ho j).edge_vert hj)
    exact yu z (hji ▸ hj)
  exact ⟨⟨fun ⟨y, hy, _⟩ => support y hy, hcover⟩,
    ⟨fun h => not_not.mp (fun hn => h (hcover hn).exists),
      fun hx ⟨y, hy⟩ => support y hy hx⟩⟩

/-- The shared matching never uses a base edge. -/
theorem sharedCuts_disjoint_base (hn : 5 ≤ n) (ho : Odd n) :
    Disjoint ((sharedCuts hn ho : (directProduct r n).Subgraph).edgeSet)
      (factorGraph ho (columnWitness hn ho) (none : Factor r n)).edgeSet := by
  rw [Set.disjoint_left]
  intro e hcut hb
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by
    simpa only [sharedCuts, Subgraph.edgeSet_iSup] using hcut)
  exact Set.disjoint_left.mp (cutMatching_disjoint_base hn ho i) hi hb

/-- A residual edge belongs to the shared matching exactly when cut in its own row cycle. -/
theorem sharedCuts_residual_iff (hn : 5 ≤ n) (ho : Odd n) (i : Fin r)
    (d : ColumnPermutation.Offset n) (e : Sym2 (Vertex r n))
    (he : e ∈ (factorGraph ho (columnWitness hn ho) (some (i, d))).edgeSet) :
    e ∈ (sharedCuts hn ho).edgeSet ↔ e ∈ (cutMatching hn ho i).edgeSet := by
  simp only [sharedCuts, Subgraph.edgeSet_iSup, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    have hji := ((cutMatching_residual_iff hn ho j i d e).mp ⟨hj, he⟩).1
    exact hji ▸ hj
  · exact fun h => ⟨i, h⟩

end OddDirectProductFactors
