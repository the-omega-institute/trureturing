/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/ScoreListAssembly
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Combine strict score obligations on consecutive lists. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision

namespace MostafaFinal

theorem scoresOn_append {k : ℕ} {a b : List (List ℕ)} :
    ScoresOn k (a ++ b) ↔ ScoresOn k a ∧ ScoresOn k b := by
  unfold ScoresOn
  simp only [List.filterMap_append, List.mem_append]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨ha, hb⟩ c (hc | hc)
    · exact ha c hc
    · exact hb c hc

end MostafaFinal
