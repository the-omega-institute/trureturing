/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Analysis.Real.Sqrt]
   utility: none
   digest: Bounds the centered midrank covariance for finite leaf and hub classes. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Tie-aware finite rank covariance and Spearman positivity for Mostafa's Problem 1. -/

open scoped BigOperators
open Finset

namespace MostafaFiniteRank

variable {V A B : Type*} [Fintype V]

private theorem sum_partition {R : Type*} [AddCommMonoid R]
    (p q r : V → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (f : V → R) (hq : ∀ v, q v → ¬ p v) (hr : ∀ v, r v ↔ ¬ p v ∧ ¬ q v) :
    ∑ v, f v = (∑ v ∈ univ.filter p, f v) + (∑ v ∈ univ.filter q, f v) +
      ∑ v ∈ univ.filter r, f v := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hp : p v
  · have hnq : ¬ q v := fun hv => hq v hv hp
    have hnr : ¬ r v := fun hv => ((hr v).mp hv).1 hp
    simp [hp, hnq, hnr]
  · by_cases hvq : q v
    · have hnr : ¬ r v := fun hv => ((hr v).mp hv).2 hvq
      simp [hp, hvq, hnr]
    · simp [hp, hvq, (hr v).mpr ⟨hp, hvq⟩]

/-- The ascending average rank of the entire tie block, with ranks starting at one. -/
def midrank [LinearOrder A] (score : V → A) (v : V) : ℚ :=
  ((univ.filter fun w => score w < score v).card : ℚ) +
    (((univ.filter fun w => score w = score v).card : ℚ) + 1) / 2

/-- The common mean of the midranks of any finite score. -/
def rankCenter (V : Type*) [Fintype V] : ℚ :=
  ((Fintype.card V : ℚ) + 1) / 2

/-- The doubled rank minus the doubled common mean. -/
def centeredDoubleRank [LinearOrder A] (score : V → A) (v : V) : ℚ :=
  2 * midrank score v - 2 * rankCenter V

private theorem centeredDoubleRank_eq_count_difference [LinearOrder A] (score : V → A) (v : V) :
    centeredDoubleRank score v = ((univ.filter fun w => score w < score v).card : ℚ) -
      ((univ.filter fun w => score v < score w).card : ℚ) := by
  have h := sum_partition (fun w => score w < score v) (fun w => score w = score v)
    (fun w => score v < score w) (fun _ => (1 : ℚ))
    (fun w hw => by simp [hw])
    (fun w => by
      constructor
      · exact fun hlt => ⟨not_lt_of_gt hlt, ne_of_gt hlt⟩
      · exact fun ⟨hnlt, hne⟩ => lt_of_le_of_ne (le_of_not_gt hnlt) (Ne.symm hne))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  unfold centeredDoubleRank midrank rankCenter
  linarith

theorem sum_centeredDoubleRank [LinearOrder A] (score : V → A) :
    ∑ v, centeredDoubleRank score v = 0 := by
  simp only [centeredDoubleRank_eq_count_difference, sum_sub_distrib]
  apply sub_eq_zero.mpr
  have count (p : V → Prop) [DecidablePred p] :
      ((univ.filter p).card : ℚ) = ∑ w, if p w then (1 : ℚ) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [count]
  exact sum_comm

/-- The number of degree-one vertices. -/
def leafCount (degree : V → ℕ) : ℕ :=
  (univ.filter fun v => degree v = 1).card

/-- The number of vertices of degree at least three. -/
def hubCount (degree : V → ℕ) : ℕ :=
  (univ.filter fun v => 3 ≤ degree v).card

/-- The entire zero-score tie block. -/
def zeroCount [Zero B] [DecidableEq B] (score : V → B) : ℕ :=
  (univ.filter fun v => score v = 0).card

/-- Combinatorial input to the finite rank inequality. -/
structure RankHypotheses [LinearOrder B] [Zero B] (degree : V → ℕ) (score : V → B) : Prop where
  degree_pos : ∀ v, 0 < degree v
  leaves_pos : 0 < leafCount degree
  hubs_le_leaves : hubCount degree ≤ leafCount degree
  score_nonneg : ∀ v, 0 ≤ score v
  leaf_score_zero : ∀ v, degree v = 1 → score v = 0
  hub_score_pos : ∀ v, 3 ≤ degree v → 0 < score v
  exists_score_pos : ∃ v, 0 < score v

/-- The shifted doubled degree rank. The shift makes every degree-two contribution zero. -/
def shiftedDegreeRank (degree : V → ℕ) (v : V) : ℚ :=
  centeredDoubleRank degree v - leafCount degree + hubCount degree

private theorem zero_score_midrank [LinearOrder B] [Zero B] (score : V → B)
    (hn : ∀ v, 0 ≤ score v) {v : V} (hv : score v = 0) :
    midrank score v = ((zeroCount score : ℚ) + 1) / 2 := by
  have hlt (w : V) : ¬ score w < 0 := not_lt_of_ge (hn w)
  simp [midrank, hv, zeroCount, hlt]

private theorem degree_partition (degree : V → ℕ) (hd : ∀ v, 0 < degree v)
    {R : Type*} [AddCommMonoid R] (f : V → R) :
    ∑ v, f v = (∑ v ∈ univ.filter (fun v => degree v = 1), f v) +
      (∑ v ∈ univ.filter (fun v => degree v = 2), f v) +
      ∑ v ∈ univ.filter (fun v => 3 ≤ degree v), f v := by
  apply sum_partition
  · intro v _
    omega
  · intro v
    have := hd v
    omega

private theorem shiftedDegreeRank_leaf (degree : V → ℕ) (hd : ∀ v, 0 < degree v)
    {v : V} (hv : degree v = 1) :
    shiftedDegreeRank degree v = (hubCount degree : ℚ) - Fintype.card V := by
  have hlt (w : V) : ¬ degree w < 1 := by have := hd w; omega
  simp [shiftedDegreeRank, centeredDoubleRank, rankCenter, midrank, hv, hlt, leafCount]
  ring

private theorem shiftedDegreeRank_two (degree : V → ℕ) (hd : ∀ v, 0 < degree v)
    {v : V} (hv : degree v = 2) : shiftedDegreeRank degree v = 0 := by
  have hlt (w : V) : degree w < 2 ↔ degree w = 1 := by have := hd w; omega
  have hc := degree_partition degree hd (fun _ => (1 : ℚ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at hc
  unfold shiftedDegreeRank centeredDoubleRank midrank rankCenter
  simp only [hv, hlt, leafCount, hubCount]
  linarith

private theorem shiftedDegreeRank_hub (degree : V → ℕ)
    {v : V} (hv : 3 ≤ degree v) :
    (Fintype.card V : ℚ) - leafCount degree - hubCount degree + 1 ≤
      shiftedDegreeRank degree v := by
  have hc :
      (univ.filter (fun w => 3 ≤ degree w)).card +
        (univ.filter (fun w => ¬ 3 ≤ degree w)).card = Fintype.card V := by
    simpa only [card_univ] using
      (card_filter_add_card_filter_not (s := (univ : Finset V)) (p := fun w => 3 ≤ degree w))
  have hlt : (univ.filter (fun w => ¬ 3 ≤ degree w)).card ≤
      (univ.filter (fun w => degree w < degree v)).card := by
    apply card_le_card
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    omega
  have heq : 1 ≤ (univ.filter (fun w => degree w = degree v)).card :=
    card_pos.mpr ⟨v, by simp⟩
  have hc' : ((univ.filter (fun w => 3 ≤ degree w)).card : ℚ) +
        ((univ.filter (fun w => ¬ 3 ≤ degree w)).card : ℚ) = Fintype.card V := by
    exact_mod_cast hc
  have hlt' : ((univ.filter (fun w => ¬ 3 ≤ degree w)).card : ℚ) ≤
      ((univ.filter (fun w => degree w < degree v)).card : ℚ) := by exact_mod_cast hlt
  have heq' : 1 ≤ ((univ.filter (fun w => degree w = degree v)).card : ℚ) := by
    exact_mod_cast heq
  have numerical_bound (n l h low below tied : ℚ)
      (hcard : h + low = n) (hbelow : low ≤ below) (htied : 1 ≤ tied) :
      n - l - h + 1 ≤ 2 * (below + (tied + 1) / 2) - 2 * ((n + 1) / 2) - l + h := by
    linarith only [hcard, hbelow, htied]
  unfold shiftedDegreeRank centeredDoubleRank rankCenter midrank hubCount
  exact numerical_bound _ _ _ _ _ _ hc' hlt' heq'

private theorem centeredDoubleRank_pos_score [LinearOrder B] [Zero B] (score : V → B)
    {v : V} (hv : 0 < score v) :
    2 * (zeroCount score : ℚ) + 1 - Fintype.card V ≤ centeredDoubleRank score v := by
  have hlt : zeroCount score ≤ (univ.filter (fun w => score w < score v)).card :=
    card_le_card (by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rwa [hw])
  have heq : 1 ≤ (univ.filter (fun w => score w = score v)).card :=
    card_pos.mpr ⟨v, by simp⟩
  have hlt' : (zeroCount score : ℚ) ≤
      ((univ.filter (fun w => score w < score v)).card : ℚ) := by exact_mod_cast hlt
  have heq' : 1 ≤ ((univ.filter (fun w => score w = score v)).card : ℚ) := by
    exact_mod_cast heq
  unfold centeredDoubleRank rankCenter midrank
  linarith

/-- The exact lower bound on the shifted doubled-midrank covariance is strictly positive. -/
theorem finite_rank_inequality [LinearOrder B] [Zero B] (degree : V → ℕ) (score : V → B)
    (H : RankHypotheses degree score) :
    let n : ℚ := Fintype.card V
    let l : ℚ := leafCount degree
    let h : ℚ := hubCount degree
    let z : ℚ := zeroCount score
    0 < n * (l - h) * (n - z) + h * (n - l) * (z + 1) ∧
      n * (l - h) * (n - z) + h * (n - l) * (z + 1) ≤
        ∑ v, shiftedDegreeRank degree v * centeredDoubleRank score v := by
  classical
  let n : ℚ := Fintype.card V
  let l : ℚ := leafCount degree
  let h : ℚ := hubCount degree
  let z : ℚ := zeroCount score
  let X := shiftedDegreeRank degree
  let Y := centeredDoubleRank score
  let L := univ.filter (fun v => degree v = 1)
  let T := univ.filter (fun v => degree v = 2)
  let U := univ.filter (fun v => 3 ≤ degree v)
  change 0 < n * (l - h) * (n - z) + h * (n - l) * (z + 1) ∧
    n * (l - h) * (n - z) + h * (n - l) * (z + 1) ≤ ∑ v, X v * Y v
  have hl : 0 < l := by
    dsimp only [l]
    exact_mod_cast H.leaves_pos
  have hhl : h ≤ l := by
    dsimp only [h, l]
    exact_mod_cast H.hubs_le_leaves
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hLZ : leafCount degree ≤ zeroCount score := by
    apply card_le_card
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact H.leaf_score_zero v hv
  have hlz : l ≤ z := by
    dsimp only [l, z]
    exact_mod_cast hLZ
  have hZN : zeroCount score < Fintype.card V := by
    obtain ⟨v, hv⟩ := H.exists_score_pos
    rw [← card_univ]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
    intro heq
    have hmem : v ∈ univ.filter (fun w => score w = 0) := heq.symm ▸ mem_univ v
    exact hv.ne' (mem_filter.mp hmem).2
  have hzn : z < n := by
    dsimp only [z, n]
    exact_mod_cast hZN
  have hn : 0 < n := by linarith
  have hnl : 0 < n - l := by linarith
  have hvLeaf (v : V) (hv : v ∈ L) : X v = h - n ∧ Y v = z - n := by
    have hd := (mem_filter.mp hv).2
    refine ⟨shiftedDegreeRank_leaf degree H.degree_pos hd, ?_⟩
    have hr := zero_score_midrank score H.score_nonneg (H.leaf_score_zero v hd)
    dsimp [Y, centeredDoubleRank, rankCenter]
    rw [hr]
    change 2 * ((z + 1) / 2) - 2 * ((n + 1) / 2) = z - n
    ring
  have hvTwo (v : V) (hv : v ∈ T) : X v = 0 :=
    shiftedDegreeRank_two degree H.degree_pos (mem_filter.mp hv).2
  have hdegreeCounts : n = l + (T.card : ℚ) + h := by
    have hpartition := degree_partition degree H.degree_pos (fun _ => (1 : ℚ))
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at hpartition
    exact hpartition
  have hvHub (v : V) (hv : v ∈ U) : 0 ≤ X v ∧ 2 * z + 1 - n ≤ Y v := by
    have hd := (mem_filter.mp hv).2
    have hx : n - l - h + 1 ≤ X v := shiftedDegreeRank_hub degree hd
    have ht : (0 : ℚ) ≤ T.card := Nat.cast_nonneg _
    exact ⟨by linarith only [hx, hdegreeCounts, ht],
      centeredDoubleRank_pos_score score (H.hub_score_pos v hd)⟩
  have hsumX : ∑ v, X v = n * (h - l) := by
    dsimp [X, shiftedDegreeRank]
    simp only [sum_add_distrib, sum_sub_distrib, sum_centeredDoubleRank, sum_const,
      nsmul_eq_mul, card_univ]
    change 0 - n * l + n * h = n * (h - l)
    ring
  have hsumLeafX : ∑ v ∈ L, X v = l * (h - n) := by
    calc
      _ = ∑ _v ∈ L, (h - n) := sum_congr rfl (fun v hv => (hvLeaf v hv).1)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; rfl
  have hsumTwoX : ∑ v ∈ T, X v = 0 :=
    sum_eq_zero hvTwo
  have hsumHubX : ∑ v ∈ U, X v = h * (n - l) := by
    have hp : ∑ v, X v = (∑ v ∈ L, X v) + (∑ v ∈ T, X v) + ∑ v ∈ U, X v :=
      degree_partition degree H.degree_pos X
    rw [hsumX, hsumLeafX, hsumTwoX] at hp
    linear_combination -hp
  have hsumLeafXY : ∑ v ∈ L, X v * Y v = l * ((h - n) * (z - n)) := by
    calc
      _ = ∑ _v ∈ L, (h - n) * (z - n) :=
        sum_congr rfl (fun v hv => by rw [(hvLeaf v hv).1, (hvLeaf v hv).2])
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; rfl
  have hsumTwoXY : ∑ v ∈ T, X v * Y v = 0 :=
    sum_eq_zero (fun v hv => by rw [hvTwo v hv, zero_mul])
  have hsumHubXY : h * (n - l) * (2 * z + 1 - n) ≤ ∑ v ∈ U, X v * Y v := by
    rw [← hsumHubX, sum_mul]
    exact sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (hvHub v hv).2 (hvHub v hv).1)
  constructor
  · rcases eq_or_lt_of_le hh with heq | hpos
    · rw [← heq]
      simpa using (mul_pos (mul_pos hn hl) (sub_pos.mpr hzn))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr hhl)) (sub_nonneg.mpr hzn.le))
        (mul_pos (mul_pos hpos hnl) (by linarith))
  · have hp : ∑ v, X v * Y v =
        (∑ v ∈ L, X v * Y v) + (∑ v ∈ T, X v * Y v) + ∑ v ∈ U, X v * Y v :=
      degree_partition degree H.degree_pos (fun v => X v * Y v)
    rw [hp, hsumLeafXY, hsumTwoXY, add_zero]
    calc
      _ = l * ((h - n) * (z - n)) + h * (n - l) * (2 * z + 1 - n) := by ring
      _ ≤ _ := add_le_add le_rfl hsumHubXY

/-- The centered Pearson numerator for the two midrank vectors, over exact rationals. -/
def rankDot [LinearOrder A] [LinearOrder B] (f : V → A) (g : V → B) : ℚ :=
  ∑ v, (midrank f v - rankCenter V) * (midrank g v - rankCenter V)

private theorem shifted_rank_dot_eq_four [LinearOrder B] (degree : V → ℕ) (score : V → B) :
    ∑ v, shiftedDegreeRank degree v * centeredDoubleRank score v = 4 * rankDot degree score := by
  have hsplit :
      (∑ v, shiftedDegreeRank degree v * centeredDoubleRank score v) =
      (∑ v, (4 * ((midrank degree v - rankCenter V) * (midrank score v - rankCenter V)) +
        ((hubCount degree : ℚ) - leafCount degree) * centeredDoubleRank score v)) := by
    apply sum_congr rfl
    intro v _
    unfold shiftedDegreeRank centeredDoubleRank
    ring
  rw [hsplit, sum_add_distrib, ← mul_sum, ← mul_sum, sum_centeredDoubleRank,
    mul_zero, add_zero, rankDot]

/-- The real Pearson denominator for the midrank vectors. -/
noncomputable def spearmanDenominator [LinearOrder A] [LinearOrder B]
    (f : V → A) (g : V → B) : ℝ :=
  Real.sqrt ((rankDot f f : ℝ) * (rankDot g g : ℝ))

/-- Spearman's rho as the Pearson correlation of ascending average ranks. -/
noncomputable def spearman [LinearOrder A] [LinearOrder B] (f : V → A) (g : V → B) : ℝ :=
  (rankDot f g : ℝ) / spearmanDenominator f g

private theorem rankDot_self_pos_of_exists [LinearOrder A] (f : V → A)
    (hv : ∃ v, midrank f v - rankCenter V ≠ 0) : 0 < rankDot f f := by
  obtain ⟨v, hv⟩ := hv
  unfold rankDot
  apply sum_pos'
  · intro w _
    exact mul_self_nonneg _
  · exact ⟨v, mem_univ v, mul_self_pos.mpr hv⟩

/-- A positive centered dot product forces both variances and the denominator to be positive. -/
private theorem spearman_pos_of_rankDot_pos [LinearOrder A] [LinearOrder B] (f : V → A) (g : V → B)
    (h : 0 < rankDot f g) :
    0 < rankDot f f ∧ 0 < rankDot g g ∧
      0 < spearmanDenominator f g ∧ 0 < spearman f g := by
  have hf : 0 < rankDot f f := by
    apply rankDot_self_pos_of_exists
    by_contra! hzero
    simp [rankDot, hzero] at h
  have hg : 0 < rankDot g g := by
    apply rankDot_self_pos_of_exists
    by_contra! hzero
    simp [rankDot, hzero] at h
  have hf' : (0 : ℝ) < rankDot f f := by exact_mod_cast hf
  have hg' : (0 : ℝ) < rankDot g g := by exact_mod_cast hg
  have hd : 0 < spearmanDenominator f g := Real.sqrt_pos.2 (mul_pos hf' hg')
  have h' : (0 : ℝ) < rankDot f g := by exact_mod_cast h
  exact ⟨hf, hg, hd, div_pos h' hd⟩

/-- The finite rank hypotheses imply positive degree and score variance and positive Spearman rho. -/
theorem spearman_pos [LinearOrder B] [Zero B] (degree : V → ℕ) (score : V → B)
    (H : RankHypotheses degree score) :
    0 < rankDot degree degree ∧ 0 < rankDot score score ∧
      0 < spearmanDenominator degree score ∧ 0 < spearman degree score := by
  obtain ⟨hpos, hle⟩ := finite_rank_inequality degree score H
  have hd := hpos.trans_le hle
  rw [shifted_rank_dot_eq_four] at hd
  exact spearman_pos_of_rankDot_pos degree score (by linarith)

end MostafaFiniteRank
