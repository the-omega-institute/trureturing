/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result; instance=D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/Boundary.every_sector_excluded
   digest: Transfer the certified finite exclusion to the full simple-graph statement. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.Reduction
import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.EmptySector
import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.TwoSector
import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.ThreeSector
import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.FourSector
import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.TwoPairsSector
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace DegreeFour

theorem every_sector_excluded {s : Fin 5} {p : List PlacedArc}
    (hp : p ∈ place (sector s)) : Excluded (placementChoices p) := by
  fin_cases s
  · exact sector0_excluded hp
  · exact sector1_excluded hp
  · exact sector2_excluded hp
  · exact sector3_excluded hp
  · exact sector4_excluded hp

/-- No 17-vertex simple 4-regular graph has a central row and the ±1 row condition. -/
theorem no_degree_four_graph [Fintype V] {a : Adj V} {root : V}
    (h : GraphConditions V a root) : False := by
  obtain ⟨e, s, p, _, hp, ht, hm, hr⟩ := graph_reduces_to_sector h
  exact cert_excludes (every_sector_excluded hp) ht hm hr

end DegreeFour

namespace DegreeFour

open SimpleGraph

def boolAdj (G : SimpleGraph V) [DecidableRel G.Adj] : Adj V :=
  fun u v => decide (G.Adj u v)

theorem withinTwo_iff_dist_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : V} (hne : u ≠ v) :
    WithinTwo (boolAdj G) u v ↔ G.dist u v ≤ 2 := by
  unfold WithinTwo boolAdj
  simp only [decide_eq_true_eq]
  constructor
  · rintro (he | ⟨w, hw, hv⟩)
    · rw [G.dist_eq_one_iff_adj.mpr he]
      decide
    · have hl := G.dist_le (Walk.cons hw (.cons hv .nil))
      simpa using hl
  · intro h
    by_cases he : G.Adj u v
    · exact Or.inl he
    · right
      have hd : G.dist u v = 2 := by
        have hlt := hconn.one_lt_dist_of_ne_of_not_adj hne he
        omega
      have hed := (hconn u v).coe_dist_eq_edist
      rw [hd] at hed
      obtain ⟨w, hw⟩ := (G.edist_eq_two_iff.mp hed.symm).2.2
      have hw' := G.mem_commonNeighbors.mp hw
      exact ⟨w, hw'.1, hw'.2.symm⟩

theorem no_degree_four_radius_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (horder : Fintype.card V = 17) (hreg : G.IsRegularOfDegree 4)
    (hconn : G.Connected) (root : V) (hroot : ∀ v, G.dist root v ≤ 2)
    (houtlier : ∀ u v w, 2 < G.dist u v → 2 < G.dist u w → v = w) : False := by
  apply no_degree_four_graph (a := boolAdj G) (root := root)
  apply source_to_graph_conditions
  refine ⟨horder, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    unfold boolAdj
    by_cases he : G.Adj u v
    · simp [he, he.symm]
    · have hn : ¬ G.Adj v u := fun e => he e.symm
      simp [he, hn]
  · intro v
    simp [boolAdj]
  · intro v
    have hN : neighbors (boolAdj G) v = G.neighborFinset v := by
      ext w
      rw [mem_neighbors, G.mem_neighborFinset]
      simp [boolAdj]
    rw [hN, G.card_neighborFinset_eq_degree]
    exact hreg v
  · intro v hv
    exact (withinTwo_iff_dist_le_two hconn hv.symm).mpr (hroot v)
  · intro u v w hv hw hnv hnw
    exact houtlier u v w
      (Nat.lt_of_not_ge (fun he => hnv ((withinTwo_iff_dist_le_two hconn hv.symm).mpr he)))
      (Nat.lt_of_not_ge (fun he => hnw ((withinTwo_iff_dist_le_two hconn hw.symm).mpr he)))

end DegreeFour
