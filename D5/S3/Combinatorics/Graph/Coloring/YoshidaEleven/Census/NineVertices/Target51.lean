/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Upper.forces_eleven; result=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51.exact
   digest: Both Ramsey thresholds of the six-edge census graph H???Gr_ are eleven. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Upper
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Lower
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.ForcingExtension

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51

open YoshidaTargetRamsey YoshidaTargetCensus YoshidaRamseyBounds

private def toCensus : Fin 9 → Fin 9 := ![5, 3, 4, 0, 1, 2, 6, 7, 8]
private def fromCensus : Fin 9 → Fin 9 := ![3, 4, 5, 1, 2, 0, 6, 7, 8]

private noncomputable def relabel : target ≃g graph6Graph "H???Gr_" := by
  refine _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.censusIso
    edges_ne toCensus ?_ rfl ?_
  · apply Function.LeftInverse.injective (g := fromCensus)
    intro a
    fin_cases a <;> rfl
  · intro a b
    change (_ = true) ↔ (_ = true)
    fin_cases a <;> fin_cases b <;> decide

private theorem evidence_graph : target = graph6Graph "H??CB?[" := by
  let e : target ≃g graph6Graph "H??CB?[" :=
    _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.censusIso
      edges_ne id Function.injective_id rfl (by
        intro a b
        change (_ = true) ↔ (_ = true)
        fin_cases a <;> fin_cases b <;> decide)
  ext a b
  exact e.map_rel_iff.symm

/-- Both least positive forcing orders are eleven for the certificate graph. -/
theorem evidence_exact :
    IsLeast {m | 0 < m ∧ OrdinaryForces (graph6Graph "H??CB?[") m} 11 ∧
    IsLeast {m | 0 < m ∧ TargetForces (graph6Graph "H??CB?[") m} 11 := by
  rw [← evidence_graph]
  exact exact_of_bounds (by decide) forces_eleven (fun m hm => lower_bound (Nat.le_of_lt_succ hm))

/-- Both least positive forcing orders are eleven for the census graph. -/
theorem exact :
    IsLeast {m | 0 < m ∧ OrdinaryForces (graph6Graph "H???Gr_") m} 11 ∧
    IsLeast {m | 0 < m ∧ TargetForces (graph6Graph "H???Gr_") m} 11 :=
  exact_of_bounds (by decide) ((forces_congr relabel 11).2.mp forces_eleven)
    (fun m hm h => lower_bound (Nat.le_of_lt_succ hm) ((forces_congr relabel m).1.mpr h))

/-- Every host of order at least eleven forces a chain for the certificate graph. -/
theorem evidence_forces_of_le {m : Nat} (hm : 11 ≤ m) :
    TargetForces (graph6Graph "H??CB?[") m :=
  targetForces_of_le hm evidence_exact.2.1.2

/-- Every host of order at least eleven forces a chain for the census graph. -/
theorem forces_of_le {m : Nat} (hm : 11 ≤ m) :
    TargetForces (graph6Graph "H???Gr_") m :=
  targetForces_of_le hm exact.2.1.2

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51
