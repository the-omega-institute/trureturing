/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Upper.forces_ten; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06.exact
   digest: Both Ramsey thresholds of the six-edge census graph E_Kw are ten. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06.Lower

/-! Both Ramsey thresholds of census graph `E_Kw` are ten. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06

open YoshidaTargetRamsey YoshidaTargetCensus YoshidaRamseyBounds

private def toCensus : Fin 6 → Fin 6 := ![0, 2, 3, 1, 4, 5]
private def fromCensus : Fin 6 → Fin 6 := ![0, 3, 1, 2, 4, 5]

private noncomputable def relabel :
    target ≃g graph6Graph "E_Kw" := by
  refine _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.censusIso
    edges_ne toCensus ?_ rfl ?_
  · apply Function.LeftInverse.injective (g := fromCensus)
    intro a
    fin_cases a <;> rfl
  · intro a b
    change (_ = true) ↔ (_ = true)
    fin_cases a <;> fin_cases b <;> decide

/-- The ordinary and target Ramsey thresholds of census graph `E_Kw` are ten. -/
theorem exact :
    IsLeast {m | 0 < m ∧ OrdinaryForces (graph6Graph "E_Kw") m} 10 ∧
    IsLeast {m | 0 < m ∧ TargetForces (graph6Graph "E_Kw") m} 10 :=
  exact_of_bounds (by decide) ((forces_congr relabel 10).2.mp forces_ten)
    (fun m hm h => lower_bound (Nat.le_of_lt_succ hm) ((forces_congr relabel m).1.mpr h))

set_option linter.style.longLine.maxLineLength 313

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SixVertices.Target06
