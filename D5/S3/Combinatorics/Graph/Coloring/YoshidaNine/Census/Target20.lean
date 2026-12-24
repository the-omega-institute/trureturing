/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target20
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target20
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target20.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target20/Upper.forces_nine; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target20.exact
   digest: Both Ramsey thresholds of the six-edge census graph F?Dco are nine. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target20.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target20.Lower

/-! Both Ramsey thresholds of the six-edge census graph `F?Dco` are nine. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target20

open YoshidaTargetRamsey YoshidaTargetCensus YoshidaRamseyBounds Replay

private def toCensus : Fin 7 → Fin 7 := ![3, 1, 2, 0, 4, 5, 6]
private def fromCensus : Fin 7 → Fin 7 := ![3, 1, 2, 0, 4, 5, 6]

private noncomputable def relabel :
    YoshidaSeven.ChainWitness.graph edges edges_ne ≃g graph6Graph "F?Dco" := by
  refine censusIso edges_ne toCensus ?_ rfl ?_
  · apply Function.LeftInverse.injective (g := fromCensus)
    intro a
    fin_cases a <;> rfl
  · intro a b
    change (_ = true) ↔ (_ = true)
    fin_cases a <;> fin_cases b <;> decide

/-- The ordinary and target Ramsey thresholds of census target `F?Dco` are nine. -/
theorem exact :
    IsLeast {m | 0 < m ∧ OrdinaryForces (graph6Graph "F?Dco") m} 9 ∧
    IsLeast {m | 0 < m ∧ TargetForces (graph6Graph "F?Dco") m} 9 :=
  exact_of_bounds (by decide) ((forces_congr relabel 9).2.mp forces_nine)
    (fun m hm h => lower_bound (Nat.le_of_lt_succ hm) ((forces_congr relabel m).1.mpr h))

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 281

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target20
