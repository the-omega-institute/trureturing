/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/MostafaIntegrated
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Relate the fast and native cover checks. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.MostafaFastCertificate
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaCoverExact

open MostafaSubdivision

namespace MostafaLeaf

def fastCoverCheck : Bool :=
  (List.finRange 7).all fun k => (cover k.val).all fastCheckCode

theorem fastCoverCheck_eq : fastCoverCheck = coverCheck := by
  have hk (k : Fin 7) : (cover k.val).all fastCheckCode = (cover k.val).all checkCode :=
    congrArg ((cover k.val).all) (funext fastCheckCode_eq)
  exact congrArg ((List.finRange 7).all) (funext hk)

theorem fastCoverCheck_iff :
    fastCoverCheck = true ↔ ∀ k (c : Code k (k+1)), Candidate c →
      4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  rw [fastCoverCheck_eq, coverCheck_iff]

end MostafaLeaf
