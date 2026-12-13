/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target27
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target27
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target27.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target27/Upper.forces_nine; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target27.exact
   digest: Both Ramsey thresholds of the six-edge census graph F@IQO are nine. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target27.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target27.Lower

/-! Both Ramsey thresholds of the six-edge census graph `F@IQO` are nine. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target27

open YoshidaTargetRamsey YoshidaTargetCensus YoshidaRamseyBounds Replay

private def toCensus : Fin 7 → Fin 7 := ![5, 6, 2, 0, 1, 3, 4]

private noncomputable def relabel :
    YoshidaSeven.ChainWitness.graph edges edges_ne ≃g graph6Graph "F@IQO" := by
  letI : DecidableRel (graph6Graph "F@IQO").Adj := by
    unfold graph6Graph
    infer_instance
  exact censusIso edges_ne toCensus (by decide) rfl (by decide)

/-- The ordinary and target Ramsey thresholds of census target `F@IQO` are nine. -/
theorem exact :
    IsLeast {m | 0 < m ∧ OrdinaryForces (graph6Graph "F@IQO") m} 9 ∧
    IsLeast {m | 0 < m ∧ TargetForces (graph6Graph "F@IQO") m} 9 :=
  exact_of_bounds (by decide) ((forces_congr relabel 9).2.mp forces_nine)
    (fun m hm h => lower_bound (Nat.le_of_lt_succ hm) ((forces_congr relabel m).1.mpr h))

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 281

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target27
