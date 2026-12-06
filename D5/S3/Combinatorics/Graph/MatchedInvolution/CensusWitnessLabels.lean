/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/CensusWitnessLabels
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/CensusWitnessLabels
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusReduction.support_iso_of_certified; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusWitnessLabels.targetIso
   digest: Each labeled terminal target is isomorphic to its corresponding six-edge witness. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusCertificates

namespace AndresRezan.Census

open SimpleGraph

private def witnessLabels : List (Σ n, Labels n) := [
  ⟨5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]⟩,
  ⟨5, [(0, 2), (0, 4), (1, 3), (1, 4), (2, 4), (3, 4)]⟩,
  ⟨6, [(0, 2), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5)]⟩,
  ⟨6, [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (3, 4)]⟩,
  ⟨6, [(0, 2), (0, 4), (1, 3), (1, 4), (2, 5), (3, 5)]⟩,
  ⟨6, [(0, 2), (0, 4), (1, 3), (1, 5), (2, 4), (3, 5)]⟩,
  ⟨7, [(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (3, 6)]⟩,
  ⟨7, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 2), (0, 4), (1, 3), (1, 5), (2, 6), (3, 6)]⟩,
  ⟨7, [(0, 2), (0, 6), (1, 3), (1, 6), (4, 6), (5, 6)]⟩,
  ⟨7, [(0, 2), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6)]⟩,
  ⟨8, [(0, 2), (1, 3), (4, 6), (4, 7), (5, 6), (5, 7)]⟩,
  ⟨8, [(0, 2), (0, 4), (0, 6), (1, 3), (1, 5), (1, 7)]⟩,
  ⟨8, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 7), (5, 7)]⟩,
  ⟨8, [(0, 2), (0, 6), (1, 3), (1, 6), (4, 7), (5, 7)]⟩,
  ⟨8, [(0, 2), (0, 4), (1, 3), (1, 5), (2, 6), (3, 7)]⟩,
  ⟨9, [(0, 2), (1, 3), (4, 8), (5, 8), (6, 8), (7, 8)]⟩,
  ⟨9, [(0, 2), (0, 8), (1, 3), (1, 8), (4, 6), (5, 7)]⟩,
  ⟨9, [(0, 6), (1, 6), (2, 7), (3, 7), (4, 8), (5, 8)]⟩,
  ⟨10, [(0, 2), (1, 3), (4, 8), (5, 8), (6, 9), (7, 9)]⟩,
  ⟨11, [(0, 2), (1, 3), (4, 6), (5, 7), (8, 10), (9, 10)]⟩,
  ⟨12, [(0, 2), (1, 3), (4, 6), (5, 7), (8, 10), (9, 11)]⟩
]

def targets : Targets := fun i ↦ witnessLabels.get i

theorem targetIso (i : Fin 22) :
    Nonempty (graphOf (targets i).2 ≃g (sixEdgeWitness i).val.2) := by
  fin_cases i
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 0).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 1).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 2).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 3).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 4).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 5).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 6).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 7).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 8).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 9).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 10).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 11).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 12).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 13).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 14).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 15).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 16).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 17).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 18).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 19).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 20).2 a b).symm⟩⟩
  · exact ⟨⟨Equiv.refl _, fun {a b} ↦ (graphOf_adj (targets 21).2 a b).symm⟩⟩

end AndresRezan.Census
