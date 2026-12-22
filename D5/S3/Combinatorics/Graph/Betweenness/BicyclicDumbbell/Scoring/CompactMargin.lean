/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/CompactMargin
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin.normalizedMargin_of_compact; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0000To0005.scaled0
   digest: Verify the strict pair-count comparison for compact score data. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactScores

namespace MostafaCompact

open MostafaIndexedMargin

def pairCount (n : Nat) (p : Nat → Nat → Bool) : Nat :=
  (((List.range n).flatMap fun s =>
    (List.range n).map fun t => (s, t)).filter fun st => p st.1 st.2).length

def marginCheck (n : Nat) (adj : Adjacency) (b : List Nat) : Bool :=
  let d := fun j => (adj.getD j []).length
  let score := fun j => b.getD j 0
  let discordant := pairCount n fun s t =>
    (s < t) && (((d s < d t) && (score t < score s)) ||
                 ((d t < d s) && (score s < score t)))
  let concordant := pairCount n fun s t =>
    (s < t) && (((d s < d t) && (score s < score t)) ||
                 ((d t < d s) && (score t < score s)))
  4 * discordant < (n - 6) * concordant

private theorem val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem pairCount_eq {n : Nat} (p : Nat → Nat → Bool) :
    pairCount n p = countPairs (fun (s t : Fin n) => p s.val t.val) := by
  have h : ((List.range n).flatMap fun s => (List.range n).map fun t => (s, t)) =
      (((List.finRange n).flatMap fun s => (List.finRange n).map fun t => (s, t)).map
        fun st => (st.1.val, st.2.val)) := by
    simp only [← val_finRange n, List.flatMap_map, List.map_flatMap, List.map_map,
      Function.comp_def]
  simp only [pairCount, countPairs, h, List.filter_map, List.length_map, Function.comp_def]

theorem marginCheck_sound {n scale : Nat} (adj : Vector (List (Fin n)) n)
    (b : Vector Nat n) (scores : Vector ℚ n) (hscale : 0 < scale)
    (hscore : ∀ x : Fin n, (b.get x : ℚ) = (scale : ℚ) * scores.get x)
    (h : marginCheck n (adjData adj) b.toList = true) :
    strictIndexedMargin adj scores := by
  let d := fun j : Fin n => (adj.get j).length
  have hd (j : Fin n) : ((adjData adj).getD j.val []).length = d j := by
    simp only [adjData_get, List.length_map, d]
  have hb (j : Fin n) : b.toList.getD j.val 0 = b.get j := by
    simp [List.getD_eq_getElem?_getD, j.isLt, Vector.get]
  have hlt (s t : Fin n) : b.get s < b.get t ↔ scores.get s < scores.get t := by
    have hscaleQ : (0 : ℚ) < (scale : ℚ) := by exact_mod_cast hscale
    calc
      b.get s < b.get t ↔ (b.get s : ℚ) < (b.get t : ℚ) := by exact_mod_cast Iff.rfl
      _ ↔ _ := by rw [hscore s, hscore t, mul_lt_mul_iff_right₀ hscaleQ]
  have hdeg (s t : Fin n) : (d s : ℚ) < (d t : ℚ) ↔ d s < d t := by
    exact_mod_cast Iff.rfl
  have hpos (s t : Fin n) : 0 < indexedComparison d scores s t ↔
      (d s < d t ∧ b.get s < b.get t) ∨ (d t < d s ∧ b.get t < b.get s) := by
    simp only [indexedComparison, mul_pos_iff, sub_pos, sub_neg, hdeg, hlt]
    exact or_comm
  have hneg (s t : Fin n) : indexedComparison d scores s t < 0 ↔
      (d s < d t ∧ b.get t < b.get s) ∨ (d t < d s ∧ b.get s < b.get t) := by
    simp only [indexedComparison, mul_neg_iff, sub_pos, sub_neg, hdeg, hlt]
    exact or_comm
  simp only [marginCheck, decide_eq_true_eq, pairCount_eq, hd, hb] at h
  have hp (s t : Fin n) :
      (decide (s.val < t.val) &&
        ((decide (d s < d t) && decide (b.get s < b.get t)) ||
         (decide (d t < d s) && decide (b.get t < b.get s)))) =
      decide (s < t ∧ 0 < indexedComparison d scores s t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.lt_def, hpos]
  have hm (s t : Fin n) :
      (decide (s.val < t.val) &&
        ((decide (d s < d t) && decide (b.get t < b.get s)) ||
         (decide (d t < d s) && decide (b.get s < b.get t)))) =
      decide (s < t ∧ indexedComparison d scores s t < 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.lt_def, hneg]
  simpa only [strictIndexedMargin, hp, hm] using h

theorem fastCheckCode_of_compact {k : Nat} (c : MostafaSubdivision.Code k (k+1))
    (adj : Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex))
    (w : Vector (Vector Entry (Fintype.card c.Vertex)) (Fintype.card c.Vertex))
    (b : Vector Nat (Fintype.card c.Vertex)) (scale : Nat)
    (ha : letI := MostafaLeaf.codeOrder c
          adj = MostafaSparseGeodesics.indexedPredecessors c.graph)
    (hBfs : bfsCheck (Fintype.card c.Vertex) (adjData adj) (witnessData w) = true)
    (hScores : scoresCheck (Fintype.card c.Vertex) scale (witnessData w) b.toList = true)
    (hMargin : marginCheck (Fintype.card c.Vertex) (adjData adj) b.toList = true) :
    MostafaLeaf.fastCheckCode c = true := by
  let table := w.map (fun row => row.map some)
  apply fastCheckCode_of_indexedMargin c adj table ha (bfsCheck_sound adj w hBfs)
    (indexedScores table) rfl
  obtain ⟨hscale, hscore⟩ := scaledScores_exact w b hScores
  exact marginCheck_sound adj b (indexedScores table) hscale hscore hMargin

end MostafaCompact
