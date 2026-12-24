/- GID: D5/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients
   generality: G
   mirror-B: D5/B/S3/Analytic/Chebyshev/ShiftedBernsteinCoefficients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bernstein coefficients of the shifted Chebyshev polynomial, their largest modulus, and means of functions of independent bits. -/

import D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Dickson

set_option autoImplicit false

open Polynomial Finset

namespace D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients

open SeriesInequalities.OccilBernsteinCorrectionRefutation (realization_unique)

private lemma sum_even_odd (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ range (2 * n + 1), f m =
      ∑ k ∈ range (n + 1), f (2 * k) + ∑ k ∈ range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun k => f (2 * k)) (n + 1), sum_range_succ (fun k => f (2 * k + 1)) n]
    ring_nf

/-- The terms with an odd power of `b` cancel, and the others are doubled. -/
private lemma add_pow_add_sub_pow (a b : ℂ) (n : ℕ) :
    ((a + b) ^ 2) ^ n + ((a - b) ^ 2) ^ n =
      2 * ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℂ) * (a ^ 2) ^ k * (b ^ 2) ^ (n - k) := by
  rw [← pow_mul, ← pow_mul, sub_eq_add_neg, add_pow, add_pow, ← sum_add_distrib, sum_even_odd,
    mul_sum]
  have hodd : ∀ k ∈ range n, a ^ (2 * k + 1) * b ^ (2 * n - (2 * k + 1)) *
      ((2 * n).choose (2 * k + 1) : ℂ) + a ^ (2 * k + 1) * (-b) ^ (2 * n - (2 * k + 1)) *
      ((2 * n).choose (2 * k + 1) : ℂ) = 0 := by
    intro k hk
    have hk := mem_range.1 hk
    rw [Odd.neg_pow (show Odd (2 * n - (2 * k + 1)) from ⟨n - k - 1, by omega⟩)]
    ring
  rw [sum_eq_zero hodd, add_zero]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  rw [show 2 * n - 2 * k = 2 * (n - k) by omega, Even.neg_pow (even_two_mul _), pow_mul, pow_mul]
  ring

/-- The shifted Chebyshev polynomial in the products `X ^ k * (1 - X) ^ (n - k)`. -/
theorem chebyshev_comp_two_mul_X_sub_one (n : ℕ) :
    (Chebyshev.T ℤ n).comp (2 * X - 1) =
      ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * ((2 * n).choose (2 * k) : ℤ[X]) * X ^ k * (1 - X) ^ (n - k) := by
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  refine Polynomial.funext fun p => ?_
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq p two_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (p - 1) two_pos
  have huv : (a + b) ^ 2 * (a - b) ^ 2 = 1 := by
    linear_combination (a ^ 2 - b ^ 2 + 1) * (ha - hb)
  have hs := (dickson_one_one_eval_add_inv _ _ huv n).trans (add_pow_add_sub_pow a b n)
  rw [show (a + b) ^ 2 + (a - b) ^ 2 = (2 * X : ℂ[X]).eval (2 * p - 1) by
      simp only [eval_mul, eval_ofNat, eval_X]; linear_combination 2 * ha + 2 * hb, ← eval_comp,
    dickson_one_one_eq_chebyshev_C, Chebyshev.C_comp_two_mul_X, eval_mul, eval_ofNat] at hs
  have hs := mul_left_cancel₀ two_ne_zero hs
  simp only [Polynomial.map_comp, Chebyshev.map_T, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_one, map_X, eval_comp, eval_sub, eval_mul, eval_ofNat,
    eval_X, eval_one, hs, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_neg,
    Polynomial.map_natCast, eval_finsetSum, eval_pow, eval_neg, eval_natCast]
  refine sum_congr rfl fun k _ => ?_
  rw [ha, hb, show p - 1 = -1 * (1 - p) by ring, mul_pow]
  ring

/-- The coefficients of the shifted Chebyshev polynomial in the Bernstein basis of degree `n`. -/
theorem chebyshev_eq_sum_bernstein_iff (n : ℕ) (a : Fin (n + 1) → ℝ) :
    (Chebyshev.T ℝ n).comp (2 * X - 1) =
        ∑ k : Fin (n + 1), C (a k) * bernsteinPolynomial ℝ n k ↔
      ∀ k : Fin (n + 1),
        a k = (-1) ^ (n - k : ℕ) * ((2 * n).choose (2 * k) / n.choose k : ℝ) := by
  have h : (Chebyshev.T ℝ n).comp (2 * X - 1) = ∑ k : Fin (n + 1),
      C ((-1) ^ (n - k : ℕ) * ((2 * n).choose (2 * k) / n.choose k : ℝ)) *
        bernsteinPolynomial ℝ n k := by
    have hz := congrArg (Polynomial.map (Int.castRingHom ℝ)) (chebyshev_comp_two_mul_X_sub_one n)
    simp only [Polynomial.map_comp, Chebyshev.map_T, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_one, map_X, Polynomial.map_sum, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_natCast] at hz
    rw [hz, ← Fin.sum_univ_eq_sum_range (fun k => (-1) ^ (n - k) * ((2 * n).choose (2 * k) : ℝ[X]) *
      X ^ k * (1 - X) ^ (n - k))]
    refine sum_congr rfl fun k _ => ?_
    have hc : (n.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 k.2)).ne'
    have he : C ((2 * n).choose (2 * k) / n.choose k : ℝ) * (n.choose k : ℝ[X]) =
        ((2 * n).choose (2 * k) : ℝ[X]) := by
      rw [← C_eq_natCast, ← C_mul, div_mul_cancel₀ _ hc, C_eq_natCast]
    rw [bernsteinPolynomial, C_mul, C_pow, C_neg, C_1, ← he]
    ring
  constructor
  · intro ha k
    exact congrFun (realization_unique n a _ (ha.symm.trans h)) k
  · intro ha
    rw [h]
    exact sum_congr rfl fun k _ => by rw [ha k]

private lemma ratio_step {n k : ℕ} (hk : k < n) :
    ((2 * n).choose (2 * (k + 1)) / n.choose (k + 1) : ℚ) * (2 * k + 1) =
      ((2 * n).choose (2 * k) / n.choose k : ℚ) * (2 * n - 2 * k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - k - 1, by omega⟩
  have h1 := Nat.choose_succ_right_eq (2 * (k + 1 + d)) (2 * k)
  have h2 := Nat.choose_succ_right_eq (2 * (k + 1 + d)) (2 * k + 1)
  have h3 := Nat.choose_succ_right_eq (k + 1 + d) k
  rw [show 2 * (k + 1 + d) - 2 * k = 2 * d + 2 by omega] at h1
  rw [show 2 * (k + 1 + d) - (2 * k + 1) = 2 * d + 1 by omega] at h2
  rw [show k + 1 + d - k = d + 1 by omega] at h3
  have hp : ((k + 1 + d).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ k + 1 + d)).ne'
  have hq : ((k + 1 + d).choose (k + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k + 1 ≤ k + 1 + d)).ne'
  have h1 : ((2 * (k + 1 + d)).choose (2 * k + 1) : ℚ) * (2 * k + 1) =
      (2 * (k + 1 + d)).choose (2 * k) * (2 * d + 2) := by exact_mod_cast h1
  have h2 : ((2 * (k + 1 + d)).choose (2 * (k + 1)) : ℚ) * (2 * k + 2) =
      (2 * (k + 1 + d)).choose (2 * k + 1) * (2 * d + 1) := by exact_mod_cast h2
  have h3 : ((k + 1 + d).choose (k + 1) : ℚ) * (k + 1) = (k + 1 + d).choose k * (d + 1) := by
    exact_mod_cast h3
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hq hp]
  have hk0 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
  apply mul_right_cancel₀ hk0
  push_cast
  generalize ((2 * (k + 1 + d)).choose (2 * (k + 1)) : ℚ) = A at *
  generalize ((2 * (k + 1 + d)).choose (2 * k + 1) : ℚ) = B at *
  generalize ((2 * (k + 1 + d)).choose (2 * k) : ℚ) = D at *
  generalize ((k + 1 + d).choose (k + 1) : ℚ) = E at *
  generalize ((k + 1 + d).choose k : ℚ) = F at *
  linear_combination (2 * k + 1) * F * h2 + (2 * d + 1) * F * h1 - 2 * D * (2 * d + 1) * h3

private lemma modulus_pos {n k : ℕ} (hk : k ≤ n) :
    0 < ((2 * n).choose (2 * k) / n.choose k : ℚ) := by
  have h1 := Nat.choose_pos hk
  have h2 := Nat.choose_pos (show 2 * k ≤ 2 * n by omega)
  positivity

private lemma modulus_lt {n k m : ℕ} (hkm : k < m) (hm : m ≤ n / 2) :
    ((2 * n).choose (2 * k) / n.choose k : ℚ) < (2 * n).choose (2 * m) / n.choose m := by
  induction m, hkm using Nat.le_induction with
  | base => exact step (by omega)
  | succ m _ ih => exact (ih (by omega)).trans (step (by omega))
where
  step {n k : ℕ} (h : k + 1 ≤ n / 2) :
      ((2 * n).choose (2 * k) / n.choose k : ℚ) <
        (2 * n).choose (2 * (k + 1)) / n.choose (k + 1) := by
    have hr := ratio_step (show k < n by omega)
    have hp := modulus_pos (show k ≤ n by omega)
    have hn : 2 * (k : ℚ) + 2 ≤ n := by exact_mod_cast (by omega : 2 * k + 2 ≤ n)
    have hk : (0 : ℚ) < 2 * k + 1 := by positivity
    refine lt_of_mul_lt_mul_right ?_ hk.le
    rw [hr]
    exact mul_lt_mul_of_pos_left (by linarith) hp

/-- The moduli of the coefficients have consecutive ratios `(2n - 2k - 1) / (2k + 1)`, and the
largest one is at the middle index, or at the two middle indices when `n` is odd. -/
theorem bernstein_modulus_ratio_and_max (n : ℕ) :
    (∀ k < n, ((2 * n).choose (2 * (k + 1)) / n.choose (k + 1) : ℚ) /
        ((2 * n).choose (2 * k) / n.choose k) = (2 * n - 2 * k - 1) / (2 * k + 1)) ∧
    ∀ k ≤ n, ((2 * n).choose (2 * k) / n.choose k : ℚ) ≤
        (2 * n).choose (2 * (n / 2)) / n.choose (n / 2) ∧
      (((2 * n).choose (2 * k) / n.choose k : ℚ) =
        (2 * n).choose (2 * (n / 2)) / n.choose (n / 2) ↔ k = n / 2 ∨ k = (n + 1) / 2) := by
  constructor
  · intro k hk
    rw [div_eq_div_iff (modulus_pos hk.le).ne' (by positivity), ratio_step hk, mul_comm]
  · have low : ∀ k ≤ n / 2, ((2 * n).choose (2 * k) / n.choose k : ℚ) ≤
        (2 * n).choose (2 * (n / 2)) / n.choose (n / 2) ∧
        (((2 * n).choose (2 * k) / n.choose k : ℚ) =
          (2 * n).choose (2 * (n / 2)) / n.choose (n / 2) ↔ k = n / 2) := by
      intro k hk
      rcases hk.lt_or_eq with h | rfl
      · have := modulus_lt h le_rfl
        exact ⟨this.le, iff_of_false this.ne h.ne⟩
      · simp
    intro k hk
    rcases le_or_gt k (n / 2) with h | h
    · obtain ⟨h1, h2⟩ := low k h
      exact ⟨h1, h2.trans ⟨Or.inl, by omega⟩⟩
    · obtain ⟨h1, h2⟩ := low (n - k) (by omega)
      rw [Nat.choose_symm hk, show 2 * (n - k) = 2 * n - 2 * k by omega,
        Nat.choose_symm (show 2 * k ≤ 2 * n by omega)] at h1 h2
      exact ⟨h1, h2.trans (by omega)⟩

/-- The number of true bits. -/
private def ones {N : ℕ} (w : Fin N → Bool) : ℕ := #{i | w i = true}

private lemma ones_lt {N : ℕ} (w : Fin N → Bool) : ones w < N + 1 :=
  Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin N))

private lemma card_ones_eq (N k : ℕ) : #{w : Fin N → Bool | ones w = k} = N.choose k := by
  trans #(powersetCard k (univ : Finset (Fin N)))
  swap
  · rw [card_powersetCard, card_univ, Fintype.card_fin]
  refine card_nbij' (fun w => ({i | w i = true} : Finset (Fin N))) (fun S i => decide (i ∈ S))
    ?_ ?_ ?_ ?_
  · intro w hw
    exact mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 (mem_coe.1 hw)).2⟩)
  · intro S hS
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    simpa [ones] using (mem_powersetCard.1 (mem_coe.1 hS)).2
  · intro w _
    ext i
    simp
  · intro S _
    ext i
    simp

private lemma prod_bits {N : ℕ} (w : Fin N → Bool) (p : ℝ) :
    (∏ i, if w i then p else 1 - p) = p ^ ones w * (1 - p) ^ (N - ones w) := by
  have h : #{i | ¬ w i = true} = N - ones w := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun i => w i = true)
    rw [card_univ, Fintype.card_fin] at this
    unfold ones
    omega
  rw [prod_ite, prod_const, prod_const, h]
  rfl

/-- The mean depends only on the sums of `s` over the words with equally many true bits. -/
private lemma mean_eq {N : ℕ} (s : (Fin N → Bool) → ℝ) (p : ℝ) :
    ∑ w, (∏ i, if w i then p else 1 - p) * s w =
      ∑ k : Fin (N + 1), p ^ (k : ℕ) * (1 - p) ^ (N - k : ℕ) * ∑ w with ones w = k, s w := by
  rw [← sum_fiberwise univ (fun w => (⟨ones w, ones_lt w⟩ : Fin (N + 1)))]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr (by simp only [Fin.ext_iff]) fun w hw => ?_
  rw [prod_bits, (mem_filter.1 hw).2]

/-- Let `S` be an infinite set of real numbers. A real polynomial agrees for every `p` in `S` with
the mean, over `N` independent bits that are true with probability `p`, of a function with values in
`[α, β]` exactly when it has coefficients in `[α, β]` in the Bernstein basis of degree `N`. For `p`
outside `[0, 1]` the mean is the same polynomial expression in `p`. -/
theorem exists_mean_of_bits_iff (N : ℕ) (α β : ℝ) (P : ℝ[X]) {S : Set ℝ} (hS : S.Infinite) :
    (∃ s : (Fin N → Bool) → ℝ, (∀ w, s w ∈ Set.Icc α β) ∧
        ∀ p ∈ S, P.eval p = ∑ w, (∏ i, if w i then p else 1 - p) * s w) ↔
      ∃ a : Fin (N + 1) → ℝ, (∀ k, a k ∈ Set.Icc α β) ∧
        P = ∑ k : Fin (N + 1), C (a k) * bernsteinPolynomial ℝ N k := by
  have hc (k : Fin (N + 1)) : (0 : ℝ) < N.choose k := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 k.2)
  constructor
  · rintro ⟨s, hs, hP⟩
    refine ⟨fun k => (∑ w with ones w = k, s w) / N.choose k, fun k => ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ (hc k), ← card_ones_eq, mul_comm, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun w _ => (hs w).1
    · rw [div_le_iff₀ (hc k), ← card_ones_eq, mul_comm, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun w _ => (hs w).2
    · refine eq_of_infinite_eval_eq _ _ (hS.mono fun p hp => ?_)
      rw [Set.mem_ofPred_eq, hP p hp, mean_eq, eval_finsetSum]
      refine sum_congr rfl fun k _ => ?_
      simp only [bernsteinPolynomial, eval_mul, eval_C, eval_natCast, eval_pow, eval_X, eval_sub,
        eval_one]
      field_simp [(hc k).ne']
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun w => a ⟨ones w, ones_lt w⟩, fun w => ha _, fun p _ => ?_⟩
    rw [mean_eq, eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    have h : ∑ w : Fin N → Bool with ones w = k, a ⟨ones w, ones_lt w⟩ = N.choose k * a k := by
      rw [← card_ones_eq, ← nsmul_eq_mul]
      refine sum_eq_card_nsmul fun w hw => ?_
      exact congrArg a (Fin.ext (mem_filter.1 hw).2)
    rw [h]
    simp only [bernsteinPolynomial, eval_mul, eval_C, eval_natCast, eval_pow, eval_X, eval_sub,
      eval_one]
    ring

end D5.S3.Analytic.Chebyshev.ShiftedBernsteinCoefficients
