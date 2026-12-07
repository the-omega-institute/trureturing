/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/ChunkCoverage
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/ChunkCoverage
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder7.steps
   digest: Coverage of lists extends to concatenation and to larger representative lists containing a checked selection. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.ConnectedCensus

namespace AndresRezan.ConnectedCensus

theorem covers_append {n : ℕ} {a b c : List (Labels n)}
    (ha : LevelCovers a c) (hb : LevelCovers b c) : LevelCovers (a ++ b) c := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact ha l h
  · exact hb l h

def selectNext {n : ℕ} (next : List (Labels n)) (indices : List ℕ) : List (Labels n) :=
  indices.filterMap fun i => next[i]?

theorem covers_selectNext {n : ℕ} {prev next localNext : List (Labels n)}
    {indices : List ℕ}
    (h : LevelCovers prev localNext) (he : localNext = selectNext next indices) :
    LevelCovers prev next := by
  intro l hl q hq hne
  obtain ⟨a, ha, p, hp⟩ := h l hl q hq hne
  rw [he, selectNext, List.mem_filterMap] at ha
  obtain ⟨i, _, hi⟩ := ha
  exact ⟨a, List.mem_of_getElem? hi, p, hp⟩

end AndresRezan.ConnectedCensus
