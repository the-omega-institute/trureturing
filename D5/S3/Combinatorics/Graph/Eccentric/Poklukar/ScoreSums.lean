/- GID: D5/S3/Combinatorics/Graph/Eccentric/Poklukar/ScoreSums
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Eccentric/Poklukar/ScoreSums
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed sums for the eccentricities on an end-alternating spine. -/

import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.LeafAllocation

/-! Finite sums in the canonical caterpillar score of arXiv:2612.16448v1. -/

open scoped BigOperators

namespace Poklukar.Caterpillar

open Poklukar.Allocation (canonical contribution score)

/-- Half the one-based rank, rounded up, at zero-based rank t. -/
def rankDepth (t : ℕ) : ℕ := (t + 2) / 2

/-- The eccentricity at zero-based rank t in the alternating order. -/
def rankedEcc (D t : ℕ) : ℚ := (D : ℚ) - (rankDepth t : ℚ)

private theorem rankDepth_even (h : ℕ) : rankDepth (2 * h) = h + 1 := by
  unfold rankDepth
  omega

private theorem rankDepth_odd (h : ℕ) : rankDepth (2 * h + 1) = h + 1 := by
  unfold rankDepth
  omega

private theorem sum_rankDepth_even (h : ℕ) :
    ∑ i ∈ Finset.range (2 * h), rankDepth i = h * (h + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = (2 * h + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, rankDepth_even, rankDepth_odd]
    ring

/-- The floor in equation (8) is exact natural division by four. -/
private theorem sum_rankDepth (q : ℕ) :
    ∑ i ∈ Finset.range q, rankDepth i = (q + 1)^2 / 4 := by
  let h := q / 2
  have hq : q = 2 * h ∨ q = 2 * h + 1 := by unfold h; omega
  rcases hq with he | ho
  · rw [he, sum_rankDepth_even]
    have hp : (2 * h + 1)^2 = 4 * (h * (h + 1)) + 1 := by ring
    rw [hp]
    omega
  · rw [ho, Finset.sum_range_succ, sum_rankDepth_even, rankDepth_even]
    have hp : (2 * h + 1 + 1)^2 = 4 * ((h + 1) * (h + 1)) := by ring
    rw [hp]
    have he : h * (h + 1) + (h + 1) = (h + 1) * (h + 1) := by ring
    rw [he]
    omega

private theorem sum_rankedEcc (D q : ℕ) :
    ∑ i ∈ Finset.range q, rankedEcc D i = (q : ℚ) * D - ((q + 1)^2 / 4 : ℕ) := by
  simp only [rankedEcc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Nat.cast_sum, sum_rankDepth]

/-- Equation (7)'s path value expressed over the rational numbers. -/
def pathValue (D : ℕ) : ℚ :=
  3 * (D : ℚ)^2 / 8 + 3 * D / 2 + (D % 2 : ℕ) / (8 : ℚ)

theorem pathValue_eq_rankedSum {D : ℕ} (hD : 0 < D) :
    2 * (D : ℚ) + (∑ i ∈ Finset.range (D - 1), rankedEcc D i) / 2 = pathValue D := by
  rw [sum_rankedEcc, pathValue, show D - 1 + 1 = D by omega]
  have hsub : ((D - 1 : ℕ) : ℚ) = D - 1 := Nat.cast_sub hD
  rw [hsub]
  let h := D / 2
  have hpar : D = 2 * h ∨ D = 2 * h + 1 := by unfold h; omega
  rcases hpar with he | ho
  · have hp : D^2 / 4 = h * h := by
      rw [he, show (2 * h)^2 = 4 * (h * h) by ring]
      omega
    have hm : D % 2 = 0 := by omega
    rw [hp, hm, he]
    push_cast
    ring
  · have hp : D^2 / 4 = h * (h + 1) := by
      rw [ho, show (2 * h + 1)^2 = 4 * (h * (h + 1)) + 1 by ring]
      omega
    have hm : D % 2 = 1 := by omega
    rw [hp, hm, ho]
    push_cast
    ring

/-- The affine coefficient A(k) in Proposition 5.1. -/
def attachmentCoeff (k : ℕ) : ℚ := (k : ℚ) + 1 / ((k : ℚ) + 2) - 1 / 2

@[simp] private theorem attachmentCoeff_zero : attachmentCoeff 0 = 0 := by norm_num [attachmentCoeff]

private theorem contribution_split (e : ℚ) (k : ℕ) :
    contribution e k = e / 2 + attachmentCoeff k * e + k := by
  unfold contribution attachmentCoeff
  ring

private theorem count_at_rank {c K : ℕ} (hc : 0 < c) (i : ℕ) :
    min c (K - c * i) =
      if i < K / c then c else if i = K / c then K % c else 0 := by
  have hmod := Nat.mod_lt K hc
  have hsum := Nat.mod_add_div K c
  by_cases hi : i < K / c
  · rw [ite_eq_left hi, min_eq_left]
    have hm := Nat.mul_le_mul_left c (show i + 1 ≤ K / c by omega)
    rw [Nat.mul_succ] at hm
    omega
  · rw [ite_eq_right hi]
    by_cases he : i = K / c
    · rw [ite_eq_left he, he]
      have hs : K - c * (K / c) = K % c := by omega
      rw [hs, min_eq_right hmod.le]
    · have hm := Nat.mul_le_mul_left c (show K / c + 1 ≤ i by omega)
      rw [Nat.mul_succ] at hm
      rw [ite_eq_right he, show K - c * i = 0 by omega, min_zero]

private theorem weighted_rank_sum {D c K m : ℕ} (hc : 0 < c) (hK : K ≤ m * c) :
    (∑ i : Fin m, attachmentCoeff (canonical c K i) * rankedEcc D i) =
      attachmentCoeff c * ((K / c : ℕ) * (D : ℚ) - (((K / c + 1)^2 / 4 : ℕ) : ℚ)) +
      attachmentCoeff (K % c) * rankedEcc D (K / c) := by
  let q := K / c
  let r := K % c
  have hsum : r + c * q = K := Nat.mod_add_div K c
  have hqm : q ≤ m := by
    exact Nat.le_of_mul_le_mul_right (by
      have hqc : q * c ≤ K := (Nat.le_div_iff_mul_le hc).mp le_rfl
      exact hqc.trans hK) hc
  have hpoint (i : ℕ) : attachmentCoeff (min c (K - c * i)) * rankedEcc D i =
      (if i < q then attachmentCoeff c * rankedEcc D i else 0) +
      (if i = q then attachmentCoeff r * rankedEcc D q else 0) := by
    rw [count_at_rank hc]
    by_cases hi : i < q
    · have hn : i ≠ q := Nat.ne_of_lt hi
      simp [q, hi, hn]
    · by_cases he : i = q
      · subst i
        simp [q, r]
      · simp [q, hi, he]
  change _ = attachmentCoeff c * ((q : ℚ) * D - ((q + 1)^2 / 4 : ℕ)) +
    attachmentCoeff r * rankedEcc D q
  change (∑ i : Fin m, (fun j : ℕ => attachmentCoeff (min c (K - c * j)) * rankedEcc D j) i) = _
  rw [Fin.sum_univ_eq_sum_range (f := fun j => attachmentCoeff (min c (K - c * j)) * rankedEcc D j)]
  simp only [hpoint, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hfull : (Finset.range m).filter (fun i => i < q) = Finset.range q := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfull, ← Finset.mul_sum, sum_rankedEcc]
  by_cases hq : q < m
  · have hsingle : (Finset.range m).filter (fun i => i = q) = {q} := by
      ext i
      simp [hq]
    rw [hsingle, Finset.sum_singleton]
  · have he : q = m := by omega
    have hr : r = 0 := by
      have hmul : c * q = m * c := by rw [he, Nat.mul_comm]
      omega
    have hempty : (Finset.range m).filter (fun i => i = q) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    simp [hempty, hr]

/-- Equation (8)'s full groups and remainder, after removing the bare internal path sum. -/
theorem canonical_score_sum {D c K m : ℕ} (hc : 0 < c) (hK : K ≤ m * c) :
    score (fun i : Fin m => rankedEcc D i) (canonical c K) =
      (∑ i ∈ Finset.range m, rankedEcc D i) / 2 + K +
      attachmentCoeff c * ((K / c : ℕ) * (D : ℚ) - (((K / c + 1)^2 / 4 : ℕ) : ℚ)) +
      attachmentCoeff (K % c) * rankedEcc D (K / c) := by
  simp only [score, contribution_split, Finset.sum_add_distrib]
  simp_rw [div_eq_mul_inv _ (2 : ℚ)]
  rw [← Finset.sum_mul, weighted_rank_sum hc hK, ← Nat.cast_sum,
    Poklukar.Allocation.canonical_sum c K hK, Fin.sum_univ_eq_sum_range]
  ring

end Poklukar.Caterpillar
