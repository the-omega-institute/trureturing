/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.forces_twelve; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54.exact
   digest: Both Ramsey thresholds of the six-edge census graph H?C?HB@ are twelve. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Lower

/-! The exact ordinary and target forcing orders of the graph `H?C?HB@`. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54

open YoshidaRamseyBounds YoshidaTargetCensus YoshidaTargetRamsey

private def toCensus : Fin 9 → Fin 9 := ![7, 3, 5, 0, 1, 2, 4, 6, 8]
private def fromCensus : Fin 9 → Fin 9 := ![3, 4, 5, 1, 6, 2, 7, 0, 8]

private noncomputable def relabel : target ≃g graph6Graph "H?C?HB@" := by
  refine YoshidaNine.Replay.censusIso edges_ne toCensus ?_ rfl ?_
  · apply Function.LeftInverse.injective (g := fromCensus)
    intro a
    fin_cases a <;> rfl
  · intro a b
    change (_ = true) ↔ (_ = true)
    fin_cases a <;> fin_cases b <;> decide

/-- The least positive ordinary and target forcing orders are both twelve for the census graph. -/
theorem exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces (graph6Graph "H?C?HB@") n} 12 ∧
    IsLeast {n | 0 < n ∧ TargetForces (graph6Graph "H?C?HB@") n} 12 :=
  exact_of_bounds (by decide) ((forces_congr relabel 12).2.mp forces_twelve)
    (fun n hn ordinary =>
      lower_bound (Nat.le_of_lt_succ hn) ((forces_congr relabel n).1.mpr ordinary))

set_option linter.style.longLine.maxLineLength 106

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54
