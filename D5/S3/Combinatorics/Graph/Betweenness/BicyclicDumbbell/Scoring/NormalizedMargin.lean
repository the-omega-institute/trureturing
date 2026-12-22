/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/ScoreRanges.scoresOn_cons_of_compact; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0000To0005.code0
   digest: Derive strict native score inequalities from compact geodesic certificates. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.ScorePredicate
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactMargin

open MostafaLeaf MostafaSubdivision MostafaIndexedMargin MostafaSparseGeodesics
open MostafaFastGeodesics MostafaSpearmanGraph MostafaPerfectReversal MostafaCompact

namespace MostafaFinal

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

/-- The strict score margin before any candidate or residual guard. -/
def NormalizedMargin {k : ℕ} (c : Code k (k+1)) : Prop :=
  letI := codeOrder c
  let adj := indexedPredecessors c.graph
  strictIndexedMargin adj (indexedScores (geodesicTableFrom adj))

theorem strict_of_normalizedMargin {k : ℕ} (c : Code k (k+1))
    (h : NormalizedMargin c) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  let := codeOrder c
  let adj := indexedPredecessors c.graph
  let b := indexedScores (geodesicTableFrom adj)
  let d := fun j : Fin (Fintype.card c.Vertex) => (adj.get j).length
  have hd := degree_eq_indexed c.graph
  have hb : (fun v : c.Vertex => b.get (vertexIndex v)) = betweenness c.graph := by
    funext v
    change (indexedScores (geodesicTableFrom adj)).get (vertexIndex v) = _
    rw [← scoreVectorFrom_eq_indexed]
    exact sparseScore_eq_betweenness c.graph v
  have hc := concordant_eq_count (d := fun v => c.graph.degree v) d b hd
  have hdis := discordant_eq_count (d := fun v => c.graph.degree v) d b hd
  rw [hb] at hc hdis
  rw [codeC_native, codeD_native, hc, hdis]
  exact h

theorem normalizedMargin_of_compact {k : ℕ} (c : Code k (k+1))
    (adj : Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex))
    (w : Vector (Vector Entry (Fintype.card c.Vertex)) (Fintype.card c.Vertex))
    (b : Vector Nat (Fintype.card c.Vertex)) (scale : Nat)
    (ha : letI := codeOrder c; adj = indexedPredecessors c.graph)
    (hBfs : bfsCheck (Fintype.card c.Vertex) (adjData adj) (witnessData w) = true)
    (hScores : scoresCheck (Fintype.card c.Vertex) scale (witnessData w) b.toList = true)
    (hMargin : marginCheck (Fintype.card c.Vertex) (adjData adj) b.toList = true) :
    NormalizedMargin c := by
  let := codeOrder c
  let tab := w.map (fun row => row.map some)
  have ht : geodesicTableFrom adj = tab := bfsCheck_sound adj w hBfs
  obtain ⟨hscale, hscore⟩ := scaledScores_exact w b hScores
  have hm : strictIndexedMargin adj (indexedScores tab) :=
    marginCheck_sound adj b (indexedScores tab) hscale hscore hMargin
  have hm' : strictIndexedMargin adj (indexedScores (geodesicTableFrom adj)) :=
    (congrArg (fun a => strictIndexedMargin adj (indexedScores a)) ht).mpr hm
  exact (congrArg (fun a => strictIndexedMargin a (indexedScores (geodesicTableFrom a))) ha).mp hm'

/-- A direct strict-inequality result from the same checked raw score and degree data. -/
theorem strict_of_compact {k : ℕ} (c : Code k (k+1))
    (adj : Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex))
    (w : Vector (Vector Entry (Fintype.card c.Vertex)) (Fintype.card c.Vertex))
    (b : Vector Nat (Fintype.card c.Vertex)) (scale : Nat)
    (ha : letI := codeOrder c; adj = indexedPredecessors c.graph)
    (hBfs : bfsCheck (Fintype.card c.Vertex) (adjData adj) (witnessData w) = true)
    (hScores : scoresCheck (Fintype.card c.Vertex) scale (witnessData w) b.toList = true)
    (hMargin : marginCheck (Fintype.card c.Vertex) (adjData adj) b.toList = true) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c :=
  strict_of_normalizedMargin c
    (normalizedMargin_of_compact c adj w b scale ha hBfs hScores hMargin)

def NormalizedScoresOn (k : ℕ) (keys : List (List ℕ)) : Prop :=
  ∀ c ∈ keys.filterMap (decodeKey k), NormalizedMargin c

theorem scoresOn_of_normalized {k : ℕ} {keys : List (List ℕ)}
    (h : NormalizedScoresOn k keys) : ScoresOn k keys :=
  fun c hc _ => strict_of_normalizedMargin c (h c hc)

theorem normalizedScoresOn_perm {k : ℕ} {a b : List (List ℕ)} (h : a.Perm b) :
    NormalizedScoresOn k a ↔ NormalizedScoresOn k b := by
  unfold NormalizedScoresOn
  constructor
  · intro hs c hc
    exact hs c ((h.filterMap (decodeKey k)).mem_iff.mpr hc)
  · intro hs c hc
    exact hs c ((h.filterMap (decodeKey k)).mem_iff.mp hc)

end MostafaFinal
