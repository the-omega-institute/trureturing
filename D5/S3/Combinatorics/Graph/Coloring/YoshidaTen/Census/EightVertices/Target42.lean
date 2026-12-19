/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Upper.forces_ten; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42.exact
   digest: Both Ramsey thresholds of the six-edge census graph G?o__K are ten. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Lower

/-! Both Ramsey thresholds of census graph `G?o__K` are ten. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42

open YoshidaTargetRamsey YoshidaTargetCensus YoshidaRamseyBounds

private def toCensus : Fin 8 → Fin 8 := ![5, 6, 0, 1, 2, 3, 4, 7]
private def fromCensus : Fin 8 → Fin 8 := ![2, 3, 4, 5, 6, 0, 1, 7]

private noncomputable def relabel :
    target ≃g graph6Graph "G?o__K" := by
  refine _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.censusIso
    edges_ne toCensus ?_ rfl ?_
  · apply Function.LeftInverse.injective (g := fromCensus)
    intro a
    fin_cases a <;> rfl
  · intro a b
    change (_ = true) ↔ (_ = true)
    fin_cases a <;> fin_cases b <;> decide

/-- The ordinary and target Ramsey thresholds of census graph `G?o__K` are ten. -/
theorem exact :
    IsLeast {m | 0 < m ∧ OrdinaryForces (graph6Graph "G?o__K") m} 10 ∧
    IsLeast {m | 0 < m ∧ TargetForces (graph6Graph "G?o__K") m} 10 :=
  exact_of_bounds (by decide) ((forces_congr relabel 10).2.mp forces_ten)
    (fun m hm h => lower_bound (Nat.le_of_lt_succ hm) ((forces_congr relabel m).1.mpr h))

set_option linter.style.longLine.maxLineLength 319

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42
