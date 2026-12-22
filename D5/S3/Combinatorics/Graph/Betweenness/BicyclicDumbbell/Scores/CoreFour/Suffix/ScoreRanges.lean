/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/ScoreRanges
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree.mostafa_problem_3; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0000To0005.code0
   digest: Assemble strict scores on slices of the ordered four-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.ScoreListAssembly

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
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

/-- Prepend a decoded key using the compact graph and score checks for its witness. -/
theorem scoresOn_cons_of_compact {k : Nat} (c : Code k (k+1))
    (adj : Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex))
    (w : Vector (Vector Entry (Fintype.card c.Vertex)) (Fintype.card c.Vertex))
    (b : Vector Nat (Fintype.card c.Vertex)) (scale : Nat)
    (vs : Vector c.Vertex (Fintype.card c.Vertex))
    (es : List (c.Vertex × c.Vertex))
    (key : List Nat) {keys : List (List Nat)}
    (hk : k ≤ 16) (hx : ∀ i, c.extra i < 16)
    (hserial : serialCode c = key)
    (hincr : increasing (vs.toList.map (vertexKey c)) = true)
    (hedges : (orderedEdges c == es) = true)
    (hadj : ((predecessorsFrom c vs es).toList == adj.toList) = true)
    (hbfs : bfsCheck (Fintype.card c.Vertex) (adjData adj) (witnessData w) = true)
    (hscores : scoresCheck (Fintype.card c.Vertex) scale (witnessData w) b.toList = true)
    (hmargin : marginCheck (Fintype.card c.Vertex) (adjData adj) b.toList = true)
    (tail : ScoresOn k keys) : ScoresOn k (key :: keys) := by
  have hdecode : decodeKey k key = some c := hserial ▸ decodeKey_serial c hk hx
  have ha : (letI := codeOrder c; indexedPredecessors c.graph) = adj := by
    rw [← predecessorsFrom_eq, vertexVector_of_increasing c vs hincr,
      beq_iff_eq.mp hedges]
    exact Vector.toList_inj.mp (beq_iff_eq.mp hadj)
  exact scoresOn_cons hdecode (strict_of_compact c adj w b scale ha.symm hbfs hscores hmargin) tail

/-- Transfer ordered-row scores to the corresponding slice of a key list. -/
theorem scoresOnRange_of_ordered {k : Nat} {keys rows : List (List Nat)} {start count : Nat}
    (h : (keys.drop start).take count = rows)
    (hs : ScoresOn k rows) : ScoresOnRange k keys start count := by
  unfold ScoresOnRange
  rw [h]
  exact hs

end MostafaFourCore
