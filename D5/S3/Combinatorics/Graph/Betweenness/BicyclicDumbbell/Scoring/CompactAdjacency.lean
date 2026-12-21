/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/CompactAdjacency
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/ScoreRanges.scoresOn_cons_of_compact; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0000To0005.vertices0
   digest: Prove the compact edge and vertex order certificate yields the indexed adjacency. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.IndexedAdjacency

namespace MostafaCompact

open MostafaSubdivision MostafaSparseGeodesics

def vertexKey {k m : Nat} (c : Code k m) : c.Vertex → Nat
  | Sum.inl i => 2 * i.val
  | Sum.inr ⟨i, j⟩ => 2 * Nat.pair i.val j.val + 1

def increasing : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x < y) && increasing xs

private theorem increasing_sound {xs : List Nat} (h : increasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    exact .cons (fun y hy => of_decide_eq_true (List.all_eq_true.mp hh.1 y hy)) (ih hh.2)

private theorem vertexVector_of_pairwise {V : Type} [Fintype V] [LinearOrder V]
    (vs : Vector V (Fintype.card V)) (hLT : vs.toList.Pairwise (· < ·)) :
    vertexVector V = vs := by
  have hn : vs.toList.Nodup := hLT.nodup
  have hu : vs.toList.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hn, Vector.length_toList]
  apply Vector.toList_inj.mp
  have hs := (List.toFinset_sort (α := V) (· ≤ ·) hn).mpr (hLT.imp le_of_lt)
  rw [hu] at hs
  simpa [vertexVector] using hs

theorem vertexVector_of_increasing {k m : Nat} (c : Code k m)
    (vs : Vector c.Vertex (Fintype.card c.Vertex))
    (h : increasing (vs.toList.map (vertexKey c)) = true) :
    letI := MostafaLeaf.codeOrder c
    vertexVector c.Vertex = vs := by
  let := MostafaLeaf.codeOrder c
  apply vertexVector_of_pairwise
  exact (List.pairwise_map (R := fun a b : Nat => a < b) (f := vertexKey c)).mp
    (increasing_sound h)

end MostafaCompact
