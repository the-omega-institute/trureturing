/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/CompactScores
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/NormalizedMargin.normalizedMargin_of_compact; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0000To0005.scaled0
   digest: Check the common scale and exact scaled betweenness scores. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactBfs
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.IndexedMargin

namespace MostafaCompact

open MostafaIndexedMargin

def readEntry (w : Witness) (i j : Nat) : Entry := entry (w.getD i []) j

def scaleCheck (n scale : Nat) (w : Witness) : Bool :=
  (0 < scale) && (List.range n).all fun s =>
    (List.range n).all fun t =>
      let c := (readEntry w s t).2
      (0 < c) && (scale % c == 0)

def scaledTerm (w : Witness) (scale x s t : Nat) : Nat :=
  if s < t && s != x && t != x then
    let (d, c) := readEntry w s t
    let (e, p) := readEntry w s x
    let (f, q) := readEntry w x t
    if e + f == d then p * q * (scale / c) else 0
  else 0

def scaledScore (n scale : Nat) (w : Witness) (x : Nat) : Nat :=
  ((List.range n).map fun s =>
    ((List.range n).map (scaledTerm w scale x s)).sum).sum

def scoresCheck (n scale : Nat) (w : Witness) (b : List Nat) : Bool :=
  scaleCheck n scale w && (List.range n).all fun x =>
    scaledScore n scale w x == b.getD x 0

@[simp] theorem readEntry_get {n : Nat} (w : Vector (Vector Entry n) n)
    (i j : Fin n) : readEntry (witnessData w) i.val j.val = (w.get i).get j := by
  simp only [readEntry, witnessData_get, entry_get]

private theorem val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem sum_range_cast {n : Nat} (f : Nat → Nat) :
    (((List.range n).map f).sum : ℚ) =
      ((List.finRange n).map fun i => (f i.val : ℚ)).sum := by
  rw [Nat.cast_list_sum, ← val_finRange n, List.map_map, List.map_map]
  rfl

private theorem scaledTerm_eq {n scale : Nat} (w : Vector (Vector Entry n) n)
    (h : scaleCheck n scale (witnessData w) = true) (x s t : Fin n) :
    (scaledTerm (witnessData w) scale x.val s.val t.val : ℚ) =
      (scale : ℚ) * (if s < t ∧ s ≠ x ∧ t ≠ x then
        indexedFraction (w.map fun row => row.map some) x s t else 0) := by
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 s.val (List.mem_range.mpr s.isLt))
    t.val (List.mem_range.mpr t.isLt)
  simp only [readEntry_get, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have hc0 : (((w.get s).get t).2 : ℚ) ≠ 0 := by exact_mod_cast hc.1.ne'
  have hdiv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc.2)
  have hdivQ : ((scale / ((w.get s).get t).2 : Nat) : ℚ) *
      (((w.get s).get t).2 : ℚ) = (scale : ℚ) := by exact_mod_cast hdiv
  simp only [scaledTerm, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, readEntry_get,
    indexedFraction, Vector.get_map, beq_iff_eq]
  have ho : (s.val < t.val ∧ s.val ≠ x.val ∧ t.val ≠ x.val) ↔
      (s < t ∧ s ≠ x ∧ t ≠ x) := by
    simp only [Fin.lt_def, ne_eq, Fin.val_inj]
  simp only [and_assoc, ho]
  split_ifs
  · push_cast
    have he := (eq_div_iff hc0).mpr hdivQ
    rw [he]
    ring
  all_goals simp

theorem scaledScores_exact {n scale : Nat} (w : Vector (Vector Entry n) n)
    (b : Vector Nat n) (h : scoresCheck n scale (witnessData w) b.toList = true) :
    0 < scale ∧ ∀ x : Fin n,
      (b.get x : ℚ) = (scale : ℚ) *
        (indexedScores (w.map fun row => row.map some)).get x := by
  have hscale : scaleCheck n scale (witnessData w) = true := (Bool.and_eq_true_iff.mp h).1
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hscale).1, ?_⟩
  intro x
  have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 x.val (List.mem_range.mpr x.isLt)
  have hget : b.toList.getD x.val 0 = b.get x := by
    simp [List.getD_eq_getElem?_getD, x.isLt, Vector.get]
  rw [hget] at hx
  rw [← beq_iff_eq.mp hx]
  simp only [scaledScore, indexedScores, Vector.get_ofFn, sum_range_cast,
    ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro s _
  congr 1
  apply List.map_congr_left
  intro t _
  exact scaledTerm_eq w hscale x s t

end MostafaCompact
