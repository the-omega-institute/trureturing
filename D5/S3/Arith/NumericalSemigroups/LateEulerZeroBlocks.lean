/- GID: D5/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/LateEulerZeroBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Arbitrarily late zero blocks of length r constrain r distinct inverse-root modes. -/

import D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography

/-!
# Late zero blocks and inverse-root modes

Vandermonde interpolation bounds the modes and gives a cutoff for the Euler exponents.
-/

open Finset Filter
open scoped Topology
open D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography

noncomputable section

namespace D5.S3.Arith.NumericalSemigroups.LateEulerZeroBlocks

/-- The power sum of the distinct modes with their multiplicities. -/
def moments {r : ℕ} (u : Fin r → ℂ) (m : Fin r → ℕ) (n : ℕ) : ℂ :=
  ∑ i, (m i : ℂ) * u i ^ n

/-- Starting positions can be chosen arbitrarily far out. -/
def LateZeroBlocks (e : ℕ → ℤ) (d : ℕ) : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, max 1 B ≤ N ∧ ∀ j < d, e (N + j) = 0

private theorem norm_moments_le {r : ℕ} (u : Fin r → ℂ) (m : Fin r → ℕ)
    {R : ℝ} (hR : ∀ i, ‖u i‖ ≤ R) (n : ℕ) :
    ‖moments u m n‖ ≤ ((∑ i, m i : ℕ) : ℝ) * R ^ n := by
  rw [moments, Nat.cast_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  gcongr
  exact hR i

private theorem norm_moebius_le (n : ℕ) :
    ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private theorem inverted {a : ℕ → ℂ} {e : ℕ → ℤ}
    (h : ∀ n > 0, a n = ∑ j ∈ n.divisors, (j : ℂ) * (e j : ℂ))
    {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ n.divisors, (ArithmeticFunction.moebius (n / j) : ℂ) * a j =
      (n : ℂ) * (e n : ℂ) := by
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun n hn => (h n hn).symm)) n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (ArithmeticFunction.moebius i : ℂ) * a j)] at hi
  exact hi

private theorem le_half_of_proper_divisor {n j : ℕ} (hn : 0 < n) (hj : j ∣ n)
    (hjn : j ≠ n) : 2 * j ≤ n := by
  obtain ⟨k, hk⟩ := hj
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  rw [hk]
  simpa [mul_comm] using Nat.mul_le_mul_left j hk2

private theorem norm_moments_at_zero {r : ℕ} {u : Fin r → ℂ} {m : Fin r → ℕ}
    {e : ℕ → ℤ} (h : ∀ n > 0, moments u m n = ∑ j ∈ n.divisors, (j : ℂ) * (e j : ℂ))
    {M : ℝ} (hM : 1 ≤ M) (hu : ∀ i, ‖u i‖ ≤ M ^ 2) {n : ℕ} (hn : 0 < n)
    (hz : e n = 0) :
    ‖moments u m n‖ ≤ (n : ℝ) * ((∑ i, m i : ℕ) : ℝ) * M ^ n := by
  have hi := inverted h hn
  rw [hz, Int.cast_zero, mul_zero,
    ← sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)] at hi
  rw [Nat.div_self hn, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul] at hi
  rw [show moments u m n = -(∑ j ∈ n.divisors.erase n,
    (ArithmeticFunction.moebius (n / j) : ℂ) * moments u m j) from eq_neg_of_add_eq_zero_right hi,
    norm_neg]
  calc
    _ ≤ ∑ j ∈ n.divisors.erase n, ‖(ArithmeticFunction.moebius (n / j) : ℂ) * moments u m j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ n.divisors.erase n, ((∑ i, m i : ℕ) : ℝ) * M ^ n := by
      refine sum_le_sum fun j hj => ?_
      have hhalf := le_half_of_proper_divisor hn
        (Nat.dvd_of_mem_divisors (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
      have hmom := norm_moments_le u m hu j
      rw [← pow_mul] at hmom
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖moments u m j‖ :=
          mul_le_mul_of_nonneg_right (norm_moebius_le _) (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact hmom.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hM hhalf) (by positivity))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      gcongr
      exact_mod_cast (card_erase_le.trans (Nat.card_divisors_le_self n))

/-- For distinct modes with positive multiplicities, arbitrarily late zero blocks
of length equal to the number of modes rule out any mode of modulus greater than one. -/
theorem norm_modes_le_one_of_late_zero_blocks {r : ℕ} (u : Fin r → ℂ)
    (m : Fin r → ℕ) (hu : Function.Injective u) (hm : ∀ i, 0 < m i)
    {e : ℕ → ℤ} (h : ∀ n > 0, moments u m n = ∑ j ∈ n.divisors, (j : ℂ) * (e j : ℂ))
    (hz : LateZeroBlocks e r) : ∀ i, ‖u i‖ ≤ 1 := by
  classical
  by_contra! hlarge
  obtain ⟨i, hi⟩ := hlarge
  obtain ⟨k, -, hk⟩ := exists_max_image (univ : Finset (Fin r)) (fun i => ‖u i‖)
    ⟨i, mem_univ _⟩
  let R : ℝ := ‖u k‖
  have hR : 1 < R := hi.trans_le (hk i (mem_univ _))
  let M := Real.sqrt R
  have hM : 1 < M := lt_of_not_ge fun h => hR.not_ge (Real.sqrt_le_one.mp h)
  have hMR : M ^ 2 = R := Real.sq_sqrt (by linarith)
  have huM : ∀ i, ‖u i‖ ≤ M ^ 2 := fun i => hMR ▸ hk i (mem_univ _)
  choose N hN hzero using hz
  have hNt : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun b => (le_max_right 1 b).trans (hN b)) tendsto_id
  let A (b : ℕ) (i : Fin r) : ℂ := (m i : ℂ) * u i ^ N b / (R : ℂ) ^ N b
  let V := LinearEquiv.ofInjectiveEndo (Matrix.vandermonde u).vecMulLinear
    (finite_moment_readout_injective hu)
  have hVa (b : ℕ) (j : Fin r) :
      V (A b) j = moments u m (N b + j) / (R : ℂ) ^ N b := by
    change finiteMomentReadout u (A b) j = _
    rw [finite_moment_readout_apply, moments, sum_div]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [A]
    simp only [pow_add, div_eq_mul_inv, mul_assoc, mul_comm]
  have hbound (b : ℕ) (j : Fin r) :
      ‖V (A b) j‖ ≤ ((∑ i, m i : ℕ) : ℝ) * M ^ (j : ℕ) *
        ((N b : ℝ) * (M⁻¹) ^ N b + (j : ℝ) * (M⁻¹) ^ N b) := by
    have hn : 0 < N b + (j : ℕ) := by have := hN b; omega
    have hb := norm_moments_at_zero h hM.le huM hn (hzero b j j.isLt)
    rw [hVa, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < R)]
    refine (div_le_div_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [← hMR, ← pow_mul, mul_comm 2 (N b), pow_mul M (N b) 2, pow_add, inv_pow]
    push_cast
    have hMn : M ^ N b ≠ 0 := pow_ne_zero _ (by linarith)
    field_simp
  have hq : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
  have hq0 : 0 ≤ M⁻¹ := inv_nonneg.mpr (by linarith)
  have hread : Tendsto (fun b => V (A b)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    change Tendsto (fun b => V (A b) j) atTop (𝓝 0)
    apply squeeze_zero_norm (fun b => hbound b j)
    simpa only [mul_zero, add_zero, Function.comp_def] using
      (((tendsto_self_mul_const_pow_of_lt_one hq0 hq).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul (j : ℝ))).const_mul
          (((∑ i, m i : ℕ) : ℝ) * M ^ (j : ℕ))).comp hNt
  have hinv := (V.symm.toLinearMap.continuous_of_finiteDimensional.tendsto 0).comp hread
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_zero]
      using hinv
  have hnorm := (tendsto_pi_nhds.mp hA k).norm
  have hconstant (b : ℕ) : ‖A b k‖ = (m k : ℝ) := by
    dsimp [A]
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (u k)), mul_div_cancel_right₀]
    exact pow_ne_zero _ (by dsimp [R] at hR; linarith)
  simp only [hconstant, Pi.zero_apply, norm_zero] at hnorm
  have hEq : (m k : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
  exact (Nat.cast_ne_zero.mpr (hm k).ne') hEq

private theorem card_divisors_le_twice_sqrt (n : ℕ) : n.divisors.card ≤ 2 * n.sqrt := by
  classical
  let small := Icc 1 n.sqrt
  have hsub : n.divisors ⊆ small ∪ small.image (fun a => n / a) := by
    intro a ha
    have hpos := Nat.pos_of_mem_divisors ha
    have hdiv := Nat.dvd_of_mem_divisors ha
    have hn := (Nat.mem_divisors.mp ha).2
    have hp := Nat.div_mul_cancel hdiv
    rcases Nat.le_sqrt_of_eq_mul hp.symm with hs | hs
    · have hcomp : 0 < n / a := Nat.pos_of_ne_zero fun h0 => hn (by simpa [h0] using hp.symm)
      have hflip : n / (n / a) = a := by
        conv_lhs => arg 1
                    rw [← hp]
        exact Nat.mul_div_cancel_left a hcomp
      exact mem_union_right _ (mem_image.mpr ⟨n / a, mem_Icc.mpr ⟨hcomp, hs⟩, hflip⟩)
    · exact mem_union_left _ (mem_Icc.mpr ⟨hpos, hs⟩)
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ small.card + (small.image (fun a => n / a)).card := card_union_le _ _
    _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
    _ = _ := by simp [small, Nat.card_Icc, two_mul]

/-- The divisor-count bound on the Möbius sum forces the integral exponent to vanish. -/
theorem exponent_eq_zero_of_bounded_moments_of_divisor_count {a : ℕ → ℂ} {e : ℕ → ℤ} {d : ℕ}
    (h : ∀ n > 0, a n = ∑ j ∈ n.divisors, (j : ℂ) * (e j : ℂ))
    (ha : ∀ n > 0, ‖a n‖ ≤ d) {n : ℕ} (hn : n.divisors.card * d < n) : e n = 0 := by
  have hpos : 0 < n := by omega
  have hb : (n : ℝ) * ‖(e n : ℂ)‖ ≤ (n.divisors.card : ℝ) * (d : ℝ) := calc
    _ = ‖(∑ j ∈ n.divisors, (ArithmeticFunction.moebius (n / j) : ℂ) * a j)‖ := by
      rw [inverted h hpos, norm_mul, Complex.norm_natCast]
    _ ≤ ∑ j ∈ n.divisors, ‖(ArithmeticFunction.moebius (n / j) : ℂ) * a j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ n.divisors, (d : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_moebius_le _) (norm_nonneg _)).trans
        (by simpa using ha j (Nat.pos_of_mem_divisors hj))
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  by_contra he
  have he' : 1 ≤ ‖(e n : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast (Int.one_le_abs he)
  have hn' : (n : ℝ) ≤ (n : ℝ) * ‖(e n : ℂ)‖ := by nlinarith
  have : (n.divisors.card : ℝ) * (d : ℝ) < n := by exact_mod_cast hn
  linarith

/-- The divisor-count test follows from the uniform quadratic cutoff. -/
theorem card_divisors_mul_lt_of_four_mul_sq_lt {d n : ℕ} (hn : 4 * d ^ 2 < n) :
    n.divisors.card * d < n := by
  have hs : 2 * d < n.sqrt ∨ 2 * d = n.sqrt := by
    apply lt_or_eq_of_le
    apply Nat.le_sqrt'.mpr
    nlinarith
  have hstrict : (2 * n.sqrt : ℕ) * d < n := by
    have hm := Nat.sqrt_le n
    rcases hs with hs | hs
    · nlinarith
    · nlinarith
  exact (Nat.mul_le_mul_right d (card_divisors_le_twice_sqrt n)).trans_lt hstrict

/-- Bounded power sums and integral exponents give an explicit finite-support bound. -/
theorem exponent_eq_zero_of_bounded_moments {a : ℕ → ℂ} {e : ℕ → ℤ} {d : ℕ}
    (h : ∀ n > 0, a n = ∑ j ∈ n.divisors, (j : ℂ) * (e j : ℂ))
    (ha : ∀ n > 0, ‖a n‖ ≤ d) {n : ℕ} (hn : 4 * d ^ 2 < n) : e n = 0 :=
  exponent_eq_zero_of_bounded_moments_of_divisor_count h ha
    (card_divisors_mul_lt_of_four_mul_sq_lt hn)

/-- Late zero blocks of distinct-mode length give the divisor-count vanishing test. -/
theorem exponent_eq_zero_of_late_zero_blocks_of_divisor_count {r : ℕ} (u : Fin r → ℂ)
    (m : Fin r → ℕ) (hu : Function.Injective u) (hm : ∀ i, 0 < m i) {e : ℕ → ℤ}
    (h : ∀ n > 0, moments u m n = ∑ j ∈ n.divisors, (j : ℂ) * (e j : ℂ))
    (hz : LateZeroBlocks e r) {n : ℕ}
    (hn : n.divisors.card * (∑ i, m i) < n) : e n = 0 := by
  apply exponent_eq_zero_of_bounded_moments_of_divisor_count h _ hn
  intro j _
  simpa using norm_moments_le u m (norm_modes_le_one_of_late_zero_blocks u m hu hm h hz) j

/-- Late zero blocks of distinct-mode length force the integer exponents to vanish above
four times the square of the total multiplicity. -/
theorem exponent_eq_zero_of_late_zero_blocks {r : ℕ} (u : Fin r → ℂ) (m : Fin r → ℕ)
    (hu : Function.Injective u) (hm : ∀ i, 0 < m i) {e : ℕ → ℤ}
    (h : ∀ n > 0, moments u m n = ∑ j ∈ n.divisors, (j : ℂ) * (e j : ℂ))
    (hz : LateZeroBlocks e r) {n : ℕ} (hn : 4 * (∑ i, m i) ^ 2 < n) : e n = 0 :=
  exponent_eq_zero_of_late_zero_blocks_of_divisor_count u m hu hm h hz
    (card_divisors_mul_lt_of_four_mul_sq_lt hn)

end D5.S3.Arith.NumericalSemigroups.LateEulerZeroBlocks
