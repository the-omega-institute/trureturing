/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47/Upper.forces_eleven; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47.exact
   digest: Both Ramsey thresholds of the six-edge census graph GGC?KK are eleven. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Lower

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47

open YoshidaTargetRamsey YoshidaTargetCensus YoshidaRamseyBounds

private def toCensus : Fin 8 → Fin 8 := ![5, 1, 3, 0, 6, 2, 4, 7]
private def fromCensus : Fin 8 → Fin 8 := ![3, 1, 5, 2, 6, 0, 4, 7]

private noncomputable def relabel : target ≃g graph6Graph "GGC?KK" := by
  refine _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.censusIso
    edges_ne toCensus ?_ rfl ?_
  · apply Function.LeftInverse.injective (g := fromCensus)
    intro a
    fin_cases a <;> rfl
  · intro a b
    change (_ = true) ↔ (_ = true)
    fin_cases a <;> fin_cases b <;> decide

/-- The least positive ordinary and target forcing orders for census graph `GGC?KK` are eleven. -/
theorem exact :
    IsLeast {m | 0 < m ∧ OrdinaryForces (graph6Graph "GGC?KK") m} 11 ∧
    IsLeast {m | 0 < m ∧ TargetForces (graph6Graph "GGC?KK") m} 11 :=
  exact_of_bounds (by decide) ((forces_congr relabel 11).2.mp forces_eleven)
    (fun m hm h => lower_bound (Nat.le_of_lt_succ hm) ((forces_congr relabel m).1.mpr h))

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47
