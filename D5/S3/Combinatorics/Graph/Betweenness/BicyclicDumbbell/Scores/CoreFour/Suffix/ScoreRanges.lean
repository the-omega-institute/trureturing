/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/ScoreRanges
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Assemble strict scores on slices of the ordered four-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.ScoreListAssembly

open MostafaLeaf MostafaSubdivision MostafaFinal

namespace MostafaFourCore

def ScoresOnRange (k : ℕ) (keys : List (List ℕ)) (start count : ℕ) : Prop :=
  ScoresOn k ((keys.drop start).take count)

theorem scoresOn_nil (k : ℕ) : ScoresOn k [] := by
  intro c hc
  simp at hc

theorem scoresOn_cons {k : ℕ} {key : List ℕ} {keys : List (List ℕ)} {c : Code k (k+1)}
    (hdecode : decodeKey k key = some c)
    (hstrict : 4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c)
    (htail : ScoresOn k keys) : ScoresOn k (key :: keys) := by
  intro d hd hconnected
  rw [List.filterMap_cons, hdecode] at hd
  rcases List.mem_cons.mp hd with rfl | htailMem
  · exact hstrict
  · exact htail d htailMem hconnected

theorem scoresOnRange_append {k : ℕ} {keys : List (List ℕ)} {start a b : ℕ}
    (ha : ScoresOnRange k keys start a) (hb : ScoresOnRange k keys (start + a) b) :
    ScoresOnRange k keys start (a + b) := by
  unfold ScoresOnRange at *
  rw [List.take_add, List.drop_drop]
  exact scoresOn_append.mpr ⟨ha, hb⟩

end MostafaFourCore
