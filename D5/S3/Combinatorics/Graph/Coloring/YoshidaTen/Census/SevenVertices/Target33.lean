/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target33
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target33
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target33.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target33/Upper.forces_ten; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target33.exact
   digest: Both Ramsey thresholds of the six-edge census graph F`?Gw are ten. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target33.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target33.Lower

/-! Both Ramsey thresholds of census graph `F`?Gw` are ten. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target33

open YoshidaTargetRamsey YoshidaTargetCensus YoshidaRamseyBounds

private def toCensus : Fin 7 → Fin 7 := ![4, 3, 0, 5, 2, 1, 6]
private def fromCensus : Fin 7 → Fin 7 := ![2, 5, 4, 1, 0, 3, 6]

private noncomputable def relabel :
    target ≃g graph6Graph "F`?Gw" := by
  refine _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.censusIso
    edges_ne toCensus ?_ rfl ?_
  · apply Function.LeftInverse.injective (g := fromCensus)
    intro a
    fin_cases a <;> rfl
  · intro a b
    change (_ = true) ↔ (_ = true)
    fin_cases a <;> fin_cases b <;> decide

/-- The ordinary and target Ramsey thresholds of census graph `F`?Gw` are ten. -/
theorem exact :
    IsLeast {m | 0 < m ∧ OrdinaryForces (graph6Graph "F`?Gw") m} 10 ∧
    IsLeast {m | 0 < m ∧ TargetForces (graph6Graph "F`?Gw") m} 10 :=
  exact_of_bounds (by decide) ((forces_congr relabel 10).2.mp forces_ten)
    (fun m hm h => lower_bound (Nat.le_of_lt_succ hm) ((forces_congr relabel m).1.mpr h))

set_option linter.style.longLine.maxLineLength 319

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices.Target33
