/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges.census_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges.census_exact
   digest: Both least positive forcing orders for the triangle and three disjoint edges are thirteen. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Lower
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges

open YoshidaTargetCensus YoshidaTargetRamsey YoshidaRamseyBounds

private noncomputable def witnessIso : target ≃g graph6Graph "H?`@?aG" :=
  YoshidaNine.Replay.censusIso edges_ne id (by decide) rfl (by
    letI : DecidableRel (graph6Graph "H?`@?aG").Adj :=
      fun _ _ => inferInstanceAs (Decidable (_ = true))
    decide)

private noncomputable def censusIso :
    graph6Graph "H?`@?aG" ≃g graph6Graph "H`?G?CB" := by
  letI : DecidableRel (graph6Graph "H?`@?aG").Adj :=
    fun _ _ => inferInstanceAs (Decidable (_ = true))
  exact graph6IsoOfRelabels
    (p := (![6, 0, 2, 4, 7, 1, 3, 5, 8] : Fin 9 → Fin 9)) (by decide +kernel)

/-- Both least positive forcing orders for the triangle and three disjoint edges are thirteen. -/
theorem census_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces (graph6Graph "H`?G?CB") n} 13 ∧
    IsLeast {n | 0 < n ∧ TargetForces (graph6Graph "H`?G?CB") n} 13 := by
  let relabel := witnessIso.trans censusIso
  exact exact_of_bounds (by decide) ((forces_congr relabel 13).2.mp forces_thirteen)
    (fun _ hn h => lower_bound (Nat.le_of_lt_succ hn) ((forces_congr relabel _).1.mpr h))

#print axioms census_exact

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges
