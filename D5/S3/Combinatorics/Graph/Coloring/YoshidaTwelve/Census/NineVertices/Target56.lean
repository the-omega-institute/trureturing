/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.forces_twelve; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56.exact
   digest: Both Ramsey thresholds of the six-edge census graph H`??OGB are twelve. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Lower
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.ForcingExtension

/-! The exact ordinary and target forcing orders of the graph `H`??OGB`. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56

open YoshidaRamseyBounds YoshidaTargetCensus YoshidaTargetRamsey

private noncomputable def witnessIso : target ≃g graph6Graph "H?`@?b?" := by
  refine YoshidaNine.Replay.censusIso edges_ne id Function.injective_id rfl ?_
  intro a b
  change (_ = true) ↔ (_ = true)
  fin_cases a <;> fin_cases b <;> decide

private def toCensus : Fin 9 → Fin 9 := ![6, 7, 0, 2, 4, 5, 1, 3, 8]
private def fromCensus : Fin 9 → Fin 9 := ![2, 6, 3, 7, 4, 5, 0, 1, 8]

/-- The witness and census labels describe isomorphic graphs. -/
noncomputable def censusIso : graph6Graph "H?`@?b?" ≃g graph6Graph "H`??OGB" :=
  witnessIso.symm.trans <| by
    refine YoshidaNine.Replay.censusIso edges_ne toCensus ?_ rfl ?_
    · apply Function.LeftInverse.injective (g := fromCensus)
      intro a
      fin_cases a <;> rfl
    · intro a b
      change (_ = true) ↔ (_ = true)
      fin_cases a <;> fin_cases b <;> decide

/-- Every host of order at least twelve forces a target chain for the census graph. -/
theorem forces_of_le {n : Nat} (hn : 12 ≤ n) : TargetForces (graph6Graph "H`??OGB") n :=
  YoshidaEleven.targetForces_of_le hn
    ((forces_congr (witnessIso.trans censusIso) 12).2.mp forces_twelve)

/-- The least positive ordinary and target forcing orders are both twelve for the census graph. -/
theorem exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces (graph6Graph "H`??OGB") n} 12 ∧
    IsLeast {n | 0 < n ∧ TargetForces (graph6Graph "H`??OGB") n} 12 :=
  exact_of_bounds (by decide) (forces_of_le (Nat.le_refl _))
    (fun n hn ordinary => lower_bound (Nat.le_of_lt_succ hn)
      ((forces_congr (witnessIso.trans censusIso) n).1.mpr ordinary))

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56
