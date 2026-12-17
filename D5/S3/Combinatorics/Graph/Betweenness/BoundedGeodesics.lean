/- GID: D5/S3/Combinatorics/Graph/Betweenness/BoundedGeodesics
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.minimum_order; instance=D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.attainmentGraph
   digest: Compute finite geodesic betweenness by finding the first nonempty native walk layer. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaSpearmanGraph

/-! The attainment proof for Mostafa's Problem 4 checks the walk layers and
scores of `MostafaMinimumOrder.attainmentGraph` in the kernel. It applies both
soundness theorems below to establish connectivity and native betweenness. -/

open SimpleGraph Finset

namespace MostafaBoundedGeodesics

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

section Length
variable [DecidableEq V]

/-- Search in increasing length, starting at zero. -/
def firstWalkLength (s t : V) : Option ℕ :=
  (List.range (Fintype.card V)).find? fun k => decide (0 < (G.finsetWalkLength k s t).card)

/-- The bounded search either finds the native distance or certifies unreachability. -/
theorem firstWalkLength_eq (s t : V) :
    firstWalkLength G s t = if G.Reachable s t then some (G.dist s t) else none := by
  classical
  let test := fun k => decide (0 < (G.finsetWalkLength k s t).card)
  change (List.range (Fintype.card V)).find? test = _
  by_cases hr : G.Reachable s t
  · rw [ite_eq_left hr, List.find?_eq_some_iff_getElem]
    obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
    have hlt : G.dist s t < Fintype.card V := hlen ▸ hp.length_lt
    refine ⟨?_, G.dist s t, by simpa using hlt, by simp, ?_⟩
    · exact decide_eq_true (Finset.card_pos.mpr ⟨p, mem_finsetWalkLength_iff.mpr hlen⟩)
    · intro j hj
      simp only [List.getElem_range, test, Bool.not_eq_true', decide_eq_false_iff_not]
      intro hpos
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      have hl : q.length = j := mem_finsetWalkLength_iff.mp hq
      exact (Nat.not_le_of_lt hj) (hl ▸ G.dist_le q)
  · rw [ite_eq_right hr, List.find?_eq_none]
    intro k _ hk
    obtain ⟨q, _⟩ := Finset.card_pos.mp (of_decide_eq_true hk)
    exact hr q.reachable

end Length

/-- Sum the fractions in the first nonempty walk layer. -/
def score [LinearOrder V] (v : V) : ℚ :=
  ∑ p ∈ MostafaGeometry.endpointPairs v,
    match firstWalkLength G p.1 p.2 with
    | none => 0
    | some k =>
      let walks := G.finsetWalkLength k p.1 p.2
      ((walks.filter (fun w => v ∈ w.support)).card : ℚ) / walks.card

theorem score_eq_betweenness [LinearOrder V] (v : V) :
    score G v = MostafaSpearmanGraph.betweenness G v := by
  rw [MostafaSpearmanGraph.betweenness_eq_ordered]
  unfold score MostafaGeometry.betweenness
  apply Finset.sum_congr rfl
  rintro ⟨s, t⟩ hst
  simp only [MostafaGeometry.endpointPairs, mem_filter, mem_univ, true_and] at hst
  rw [firstWalkLength_eq]
  split_ifs with hr
  · rfl
  · have hd := dist_eq_zero_of_not_reachable hr
    simp [MostafaGeometry.pathFraction, MostafaGeometry.throughCount,
      MostafaGeometry.geodesics, hd, finsetWalkLength, hst.1.ne]

end MostafaBoundedGeodesics
