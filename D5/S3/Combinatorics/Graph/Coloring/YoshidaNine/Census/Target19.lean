/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target19
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target19
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target19.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target19/Upper.forces_nine; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target19.exact
   digest: Both Ramsey thresholds of the six-edge census graph F?C^? are nine. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target19.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target19.Lower

/-! Both Ramsey thresholds of the six-edge census graph `F?C^?` are nine. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target19

open YoshidaTargetRamsey YoshidaTargetCensus YoshidaRamseyBounds Replay

private def toCensus : Fin 7 → Fin 7 := ![3, 0, 1, 2, 4, 5, 6]
private def fromCensus : Fin 7 → Fin 7 := ![1, 2, 3, 0, 4, 5, 6]

private noncomputable def relabel :
    YoshidaSeven.ChainWitness.graph edges edges_ne ≃g graph6Graph "F?C^?" := by
  refine censusIso edges_ne toCensus ?_ rfl ?_
  · apply Function.LeftInverse.injective (g := fromCensus)
    intro a
    fin_cases a <;> rfl
  · intro a b
    change (_ = true) ↔ (_ = true)
    fin_cases a <;> fin_cases b <;> decide

/-- The ordinary and target Ramsey thresholds of census target `F?C^?` are nine. -/
theorem exact :
    IsLeast {m | 0 < m ∧ OrdinaryForces (graph6Graph "F?C^?") m} 9 ∧
    IsLeast {m | 0 < m ∧ TargetForces (graph6Graph "F?C^?") m} 9 :=
  exact_of_bounds (by decide) ((forces_congr relabel 9).2.mp forces_nine)
    (fun m hm h => lower_bound (Nat.le_of_lt_succ hm) ((forces_congr relabel m).1.mpr h))

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 281

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target19
