/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/ScorePredicate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Define strict score obligations on connected decodings of a key list. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits

open MostafaLeaf MostafaSubdivision

namespace MostafaFinal

/-- Strict score obligations on connected decodings of the supplied keys. -/
def ScoresOn (k : ℕ) (keys : List (List ℕ)) : Prop :=
  ∀ c ∈ keys.filterMap (decodeKey k), c.graph.Connected →
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c

end MostafaFinal
