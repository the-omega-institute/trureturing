/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/ScorePredicate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Define strict score obligations on a finite key list and prove permutation invariance. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits

open MostafaLeaf MostafaSubdivision

namespace MostafaFinal

/-- Strict score obligations on connected decodings of the supplied keys. -/
def ScoresOn (k : ℕ) (keys : List (List ℕ)) : Prop :=
  ∀ c ∈ keys.filterMap (decodeKey k), c.graph.Connected →
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c

theorem scoresOn_perm {k : ℕ} {a b : List (List ℕ)} (h : a.Perm b) :
    ScoresOn k a ↔ ScoresOn k b := by
  unfold ScoresOn
  constructor
  · intro hs c hc
    exact hs c ((h.filterMap (decodeKey k)).mem_iff.mpr hc)
  · intro hs c hc
    exact hs c ((h.filterMap (decodeKey k)).mem_iff.mp hc)

end MostafaFinal
