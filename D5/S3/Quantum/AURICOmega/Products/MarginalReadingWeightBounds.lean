/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weights with nonnegative flip values: c S <= c empty, 2^N c empty >= 1, pair weights. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification

/-! Bounds on the weights of a law whose flip values are nonnegative.

The value of the mixture `mixture c` at the flip configuration of `A` is
`∑ S, c S * (-1) ^ |S ∩ A|`; for a marginal reading these flip values are nonnegative exactly
when the reading is nonnegative everywhere. For weights `c` with nonnegative flip values the
inversion `2 ^ N * c S = ∑ A, (-1) ^ |S ∩ A| * flip A` gives `c S ≤ c ∅`, with equality exactly
when the flip value vanishes at every set meeting `S` in an odd number of cells, and for total
weight one `1 ≤ 2 ^ N * c ∅` with equality only for the uniform weights. A fair law has total
weight one, and its weighted mean size of a set is `N / 2`; so for nonnegative flip values some
set of positive weight contains more than half of the cells. For any weights the flip value of
a pair `{a, b}` of distinct cells is the total weight minus twice the weights of the sets
containing `a` and `b` plus four times the weight of the sets containing both; for a fair law
this is `4 * w - 1`, where `w` is the weight of the sets containing both cells. -/

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification

variable {N : ℕ} {c : Finset (Fin N) → ℝ}

/-- The gap between the weight of the empty set and the weight of `S`, scaled by `2 ^ N`, is
the sum of the flip values weighted by `1 - (-1) ^ |S ∩ A|`. -/
private theorem two_pow_mul_sub (c : Finset (Fin N) → ℝ) (S : Finset (Fin N)) :
    2 ^ N * (c ∅ - c S) =
      ∑ A : Finset (Fin N), (1 - (-1) ^ (S ∩ A).card) * mixture c 1 (signFlip A) := by
  have h0 := sum_mixture_one_flip c ∅
  have h1 := sum_mixture_one_flip c S
  simp only [Finset.empty_inter, Finset.card_empty, pow_zero, one_mul] at h0
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h0, h1]
  ring

/-- The factor `1 - (-1) ^ n` is nonnegative. -/
private theorem one_sub_neg_one_pow_nonneg (n : ℕ) : 0 ≤ 1 - (-1 : ℝ) ^ n := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num

/-- If all flip values `∑ S, c S * (-1) ^ |S ∩ A|` are nonnegative, no set carries more weight
than the empty set. -/
theorem le_empty (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) (S : Finset (Fin N)) :
    c S ≤ c ∅ := by
  have h : 0 ≤ 2 ^ N * (c ∅ - c S) := (two_pow_mul_sub c S).symm ▸
    Finset.sum_nonneg fun A _ => mul_nonneg (one_sub_neg_one_pow_nonneg _) (hf A)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity)).mp h)

/-- If all flip values are nonnegative, the set `S` carries as much weight as the empty set
exactly when the flip value vanishes at every `A` meeting `S` in an odd number of cells. -/
theorem eq_empty_iff (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) (S : Finset (Fin N)) :
    c S = c ∅ ↔ ∀ A, Odd (S ∩ A).card → mixture c 1 (signFlip A) = 0 := by
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hiff : c S = c ∅ ↔ 2 ^ N * (c ∅ - c S) = 0 := by
    rw [mul_eq_zero, or_iff_right h2, sub_eq_zero, eq_comm]
  rw [hiff, two_pow_mul_sub, Finset.sum_eq_zero_iff_of_nonneg fun A _ =>
    mul_nonneg (one_sub_neg_one_pow_nonneg _) (hf A)]
  refine forall_congr' fun A => ?_
  rcases Nat.even_or_odd (S ∩ A).card with he | ho
  · simp [he.neg_one_pow, Nat.not_odd_iff_even.mpr he]
  · simp only [Finset.mem_univ, true_implies, ho.neg_one_pow, ho]
    constructor
    · intro h
      linarith
    · intro h
      rw [h, mul_zero]

/-- A fair law on `N` cells has total weight one as soon as there is a cell. -/
theorem sum_eq_one (hc : IsFairLaw c) (a : Fin N) : ∑ S, c S = 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => a ∈ S), hc.sum_mem a,
    hc.sum_notMem a]
  norm_num

/-- For weights of total one with nonnegative flip values, the empty set carries weight at
least `2 ^ (-N)`, with equality exactly when every set carries weight `2 ^ (-N)`. -/
theorem one_le_two_pow_mul_empty (h1 : ∑ S, c S = 1)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    1 ≤ 2 ^ N * c ∅ ∧ (2 ^ N * c ∅ = 1 ↔ ∀ S, c S = 1 / 2 ^ N) := by
  have hsum : ∑ _S : Finset (Fin N), c ∅ = 2 ^ N * c ∅ := by
    simp [Finset.card_univ, Fintype.card_finset]
  have hle : ∑ S, c S ≤ ∑ _S : Finset (Fin N), c ∅ :=
    Finset.sum_le_sum fun S _ => le_empty hf S
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  refine ⟨by linarith, fun h S => ?_, fun h => ?_⟩
  · have h0 : ∑ T, (c ∅ - c T) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hS := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => sub_nonneg.mpr (le_empty hf T)).mp
      h0 S (Finset.mem_univ S)
    rw [eq_div_iff h2.ne', mul_comm, show c S = c ∅ by linarith]
    exact h
  · rw [h ∅]
    field_simp

/-- For weights of total one with nonnegative flip values, the empty set has positive weight. -/
theorem empty_pos (h1 : ∑ S, c S = 1) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) : 0 < c ∅ := by
  have h := (one_le_two_pow_mul_empty h1 hf).1
  exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ N)).mp (by linarith)

/-- If the sets containing each cell carry total weight one half, the weights times the sizes
of the sets add up to `N / 2`. -/
theorem sum_mul_card (hc : ∀ a, ∑ S with a ∈ S, c S = 1 / 2) :
    ∑ S, c S * S.card = N / 2 := by
  have h : ∀ S : Finset (Fin N), c S * S.card = ∑ a, if a ∈ S then c S else 0 := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_filter, hc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For any weights the flip value of a pair of distinct cells `a, b` is the total weight,
minus twice the weight of the sets containing `a`, minus twice the weight of the sets
containing `b`, plus four times the weight of the sets containing both. -/
theorem mixture_one_flip_pair (c : Finset (Fin N) → ℝ) {a b : Fin N} (hab : a ≠ b) :
    mixture c 1 (signFlip {a, b}) = ∑ S, c S - 2 * ∑ S with a ∈ S, c S -
      2 * ∑ S with b ∈ S, c S + 4 * ∑ S with a ∈ S ∧ b ∈ S, c S := by
  have hS : ∀ S : Finset (Fin N), c S * (-1 : ℝ) ^ (S ∩ {a, b}).card =
      c S - 2 * (if a ∈ S then c S else 0) - 2 * (if b ∈ S then c S else 0) +
        4 * (if a ∈ S ∧ b ∈ S then c S else 0) := by
    intro S
    have hp : (-1 : ℝ) ^ (S ∩ {a, b}).card =
        ∏ x ∈ ({a, b} : Finset (Fin N)), if x ∈ S then -1 else 1 := by
      rw [Finset.prod_ite_mem, Finset.prod_const, Finset.inter_comm]
    rw [hp, Finset.prod_pair hab]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb] <;> ring
  rw [mixture_one_flip]
  simp only [hS, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter]

/-- For a fair law on `N ≥ 1` cells with nonnegative flip values, some set of positive weight
contains more than half of the cells. -/
theorem exists_lt_two_mul_card (hc : IsFairLaw c) (hN : 0 < N)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) : ∃ S, 0 < c S ∧ N < 2 * S.card := by
  by_contra h
  push Not at h
  have h1 := sum_eq_one hc ⟨0, hN⟩
  have hc0 := empty_pos h1 hf
  have hlt : ∑ S, c S * (2 * S.card : ℝ) < ∑ S, c S * N := by
    refine Finset.sum_lt_sum (fun S _ => ?_) ⟨∅, Finset.mem_univ _, ?_⟩
    · rcases (hc.nonneg S).lt_or_eq with hS | hS
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h S hS) hS.le
      · rw [← hS, zero_mul, zero_mul]
    · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_pos hc0 (by exact_mod_cast hN)
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  have hm := sum_mul_card hc.sum_mem
  have e : ∑ S, c S * (2 * S.card : ℝ) = 2 * ∑ S, c S * S.card := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [e, hm] at hlt
  linarith

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
