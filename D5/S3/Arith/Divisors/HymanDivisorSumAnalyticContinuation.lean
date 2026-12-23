/- GID: D5/S3/Arith/Divisors/HymanDivisorSumAnalyticContinuation
   generality: G
   mirror-B: D5/B/S3/Arith/Divisors/HymanDivisorSumAnalyticContinuation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The fixed-frequency divisor-sum coefficient and main term extend to the right half-plane. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Analytic continuation of Hyman's divisor-sum main term

For a fixed real frequency, the normalized Euler factors differ from one by
a summable prime bound on every smaller right half-plane. Their product,
the coefficient including its dilution denominator, and the rotated main
term are holomorphic on the right half-plane.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation

open scoped BigOperators

noncomputable section

/-- The open half-plane to the right of the real coordinate `δ`. -/
def halfPlane (δ : ℝ) : Set ℂ := {k | δ < k.re}

private theorem isOpen_halfPlane (δ : ℝ) : IsOpen (halfPlane δ) :=
  isOpen_lt continuous_const Complex.continuous_re

private def primePower (p : Nat.Primes) (k : ℂ) : ℂ := (p.val : ℂ) ^ (-k)

private def localLog (p : Nat.Primes) (a : ℕ) (k : ℂ) : ℂ :=
  Complex.log (1 - primePower p k ^ (a + 1)) - Complex.log (1 - primePower p k)

private def geometricSum (p : Nat.Primes) (a : ℕ) (k : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (a + 1), (p.val : ℝ) ^ (-((j : ℝ) * k))

private theorem one_lt_prime (p : Nat.Primes) : 1 < (p.val : ℝ) := by
  exact_mod_cast p.property.one_lt

private theorem norm_primePower (p : Nat.Primes) (k : ℂ) :
    ‖primePower p k‖ = (p.val : ℝ) ^ (-k.re) := by
  simp only [primePower, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]

private theorem norm_primePower_lt_one (p : Nat.Primes) {k : ℂ} (hk : 0 < k.re) :
    ‖primePower p k‖ < 1 := by
  rw [norm_primePower]
  exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_prime p) (neg_neg_of_pos hk)

private theorem one_sub_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z).re := by
  simpa only [Complex.sub_re, Complex.one_re, sub_pos] using
    (Complex.re_le_norm z).trans_lt hz

private theorem norm_pow_succ_le {z : ℂ} (hz : ‖z‖ ≤ 1) (a : ℕ) :
    ‖z ^ (a + 1)‖ ≤ ‖z‖ := by
  rw [norm_pow, pow_succ]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private theorem localLog_arguments_re_pos (p : Nat.Primes) (a : ℕ) {k : ℂ}
    (hk : 0 < k.re) :
    0 < (1 - primePower p k ^ (a + 1)).re ∧ 0 < (1 - primePower p k).re := by
  have h := norm_primePower_lt_one p hk
  exact ⟨one_sub_re_pos ((norm_pow_succ_le h.le a).trans_lt h), one_sub_re_pos h⟩

private theorem differentiableOn_localLog (p : Nat.Primes) (a : ℕ) :
    DifferentiableOn ℂ (localLog p a) (halfPlane 0) := by
  have hz : DifferentiableOn ℂ (primePower p) (halfPlane 0) := by
    unfold primePower
    exact (differentiableOn_id.neg).const_cpow
      (Or.inl (by exact_mod_cast p.property.ne_zero))
  have h₁ : DifferentiableOn ℂ (fun k => (1 : ℂ) - primePower p k ^ (a + 1))
      (halfPlane 0) := (differentiableOn_const _).sub (hz.pow _)
  have h₂ : DifferentiableOn ℂ (fun k => (1 : ℂ) - primePower p k)
      (halfPlane 0) := (differentiableOn_const _).sub hz
  exact (h₁.clog fun k hk => Complex.mem_slitPlane_iff.mpr
    (Or.inl (localLog_arguments_re_pos p a hk).1)).sub
      (h₂.clog fun k hk => Complex.mem_slitPlane_iff.mpr
        (Or.inl (localLog_arguments_re_pos p a hk).2))

private theorem geometricSum_eq_sum_powers (p : Nat.Primes) (a : ℕ) (k : ℝ) :
    geometricSum p a k = ∑ j ∈ Finset.range (a + 1), ((p.val : ℝ) ^ (-k)) ^ j := by
  unfold geometricSum
  apply Finset.sum_congr rfl
  intro j _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

private theorem geometricSum_eq_quotient (p : Nat.Primes) (a : ℕ) {k : ℝ} (hk : 0 < k) :
    geometricSum p a k = (1 - ((p.val : ℝ) ^ (-k)) ^ (a + 1)) / (1 - (p.val : ℝ) ^ (-k)) := by
  have hlt := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_prime p) (neg_neg_of_pos hk)
  rw [geometricSum_eq_sum_powers, eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))]
  exact geom_sum_mul_neg _ _

private theorem primePower_ofReal (p : Nat.Primes) (k : ℝ) :
    primePower p k = (((p.val : ℝ) ^ (-k) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp only [primePower, Complex.ofReal_neg, Complex.ofReal_natCast]

private theorem localLog_ofReal (p : Nat.Primes) (a : ℕ) {k : ℝ} (hk : 0 < k) :
    localLog p a (k : ℂ) = ((Real.log (geometricSum p a k) : ℝ) : ℂ) := by
  let z : ℝ := (p.val : ℝ) ^ (-k)
  have hz₀ : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz₁ : z < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (one_lt_prime p) (neg_neg_of_pos hk)
  have hnum : 0 < 1 - z ^ (a + 1) := by
    apply sub_pos.mpr
    have hpow : z ^ (a + 1) ≤ z := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hz₀ (pow_le_one₀ hz₀ hz₁.le)
    exact hpow.trans_lt hz₁
  have hden : 0 < 1 - z := sub_pos.mpr hz₁
  rw [localLog, primePower_ofReal, geometricSum_eq_quotient p a hk]
  change Complex.log (1 - (z : ℂ) ^ (a + 1)) - Complex.log (1 - (z : ℂ)) =
    ((Real.log ((1 - z ^ (a + 1)) / (1 - z)) : ℝ) : ℂ)
  rw [Real.log_div hnum.ne' hden.ne', Complex.ofReal_sub,
    Complex.ofReal_log hnum.le, Complex.ofReal_log hden.le]
  push_cast
  rfl

private theorem norm_primePower_le (p : Nat.Primes) {δ : ℝ} {k : ℂ} (hk : δ ≤ k.re) :
    ‖primePower p k‖ ≤ (p.val : ℝ) ^ (-δ) := by
  rw [norm_primePower]
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_prime p).le (neg_le_neg hk)

private theorem primeDecay_le (p : Nat.Primes) {δ : ℝ} (hδ : 0 < δ) :
    (p.val : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ (-δ) :=
  Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast p.property.two_le)
    (neg_nonpos.mpr hδ.le)

private theorem twoDecay_lt_one {δ : ℝ} (hδ : 0 < δ) : (2 : ℝ) ^ (-δ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ)

private theorem norm_log_one_sub_le {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) (hρ : ρ < 1) :
    ‖Complex.log (1 - w)‖ ≤ ((1 - ρ)⁻¹ + 1) * ‖w‖ := by
  have hw₁ : ‖w‖ < 1 := hw.trans_lt hρ
  have hinv : (1 - ‖w‖)⁻¹ ≤ (1 - ρ)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr hρ) (sub_le_sub_left hw 1)
  have hsq : ‖w‖ ^ 2 ≤ ‖w‖ := by
    rw [pow_two]
    exact mul_le_of_le_one_left (norm_nonneg _) hw₁.le
  have hnonneg : 0 ≤ (1 - ‖w‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hw₁).le
  have hlog : ‖Complex.log (1 - w)‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 + ‖w‖ := by
    simpa only [sub_eq_add_neg, norm_neg] using
      (Complex.norm_log_one_add_le (z := -w) (by simpa only [norm_neg] using hw₁))
  calc
    ‖Complex.log (1 - w)‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 + ‖w‖ := hlog
    _ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ + ‖w‖ :=
      add_le_add (div_le_self (mul_nonneg (sq_nonneg _) hnonneg) one_le_two) le_rfl
    _ ≤ ‖w‖ * (1 - ρ)⁻¹ + ‖w‖ :=
      add_le_add (mul_le_mul hsq hinv hnonneg (norm_nonneg _)) le_rfl
    _ = ((1 - ρ)⁻¹ + 1) * ‖w‖ := by ring

private def logBound (δ : ℝ) : ℝ := 2 * ((1 - (2 : ℝ) ^ (-δ))⁻¹ + 1)

private theorem norm_localLog_le (p : Nat.Primes) (a : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {k : ℂ} (hk : δ ≤ k.re) :
    ‖localLog p a k‖ ≤ logBound δ * (p.val : ℝ) ^ (-δ) := by
  let ρ : ℝ := (2 : ℝ) ^ (-δ)
  have hρ : ρ < 1 := twoDecay_lt_one hδ
  have hz := norm_primePower_le p hk
  have hzρ : ‖primePower p k‖ ≤ ρ := hz.trans (primeDecay_le p hδ)
  have hpow := norm_pow_succ_le (hzρ.trans hρ.le) a
  have hC : 0 ≤ (1 - ρ)⁻¹ + 1 :=
    add_nonneg (inv_nonneg.mpr (sub_pos.mpr hρ).le) zero_le_one
  unfold localLog
  calc
    _ ≤ ‖Complex.log (1 - primePower p k ^ (a + 1))‖ +
        ‖Complex.log (1 - primePower p k)‖ := norm_sub_le _ _
    _ ≤ ((1 - ρ)⁻¹ + 1) * ‖primePower p k ^ (a + 1)‖ +
        ((1 - ρ)⁻¹ + 1) * ‖primePower p k‖ :=
      add_le_add (norm_log_one_sub_le (hpow.trans hzρ) hρ) (norm_log_one_sub_le hzρ hρ)
    _ ≤ ((1 - ρ)⁻¹ + 1) * (p.val : ℝ) ^ (-δ) +
        ((1 - ρ)⁻¹ + 1) * (p.val : ℝ) ^ (-δ) :=
      add_le_add (mul_le_mul_of_nonneg_left (hpow.trans hz) hC) (mul_le_mul_of_nonneg_left hz hC)
    _ = _ := by unfold logBound; change _ = 2 * ((1 - ρ)⁻¹ + 1) * _; ring

private def recipPrime (p : Nat.Primes) : ℝ := (p.val : ℝ)⁻¹

private theorem recipPrime_pos (p : Nat.Primes) : 0 < recipPrime p :=
  inv_pos.mpr (Nat.cast_pos.mpr p.property.pos)

private theorem recipPrime_lt_one (p : Nat.Primes) : recipPrime p < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_prime p)

private def phase (τ : ℝ) (p : Nat.Primes) (a : ℕ) (k : ℂ) : ℂ :=
  Complex.exp ((τ : ℂ) * Complex.I * localLog p a k)

private theorem phase_zero (τ : ℝ) (p : Nat.Primes) (k : ℂ) : phase τ p 0 k = 1 := by
  simp [phase, localLog]

private theorem phase_ofReal (τ : ℝ) (p : Nat.Primes) (a : ℕ) {k : ℝ} (hk : 0 < k) :
    phase τ p a (k : ℂ) = (geometricSum p a k : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  have hpos : 0 < geometricSum p a k := by
    rw [geometricSum_eq_sum_powers]
    refine Finset.sum_pos' (fun j _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) j) ?_
    exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
  have hne : (geometricSum p a k : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [phase, localLog_ofReal p a hk, Complex.cpow_def_of_ne_zero hne,
    ← Complex.ofReal_log hpos.le, mul_comm]

private def phaseBound (τ δ : ℝ) : ℝ :=
  (|τ| * logBound δ) * Real.exp (|τ| * logBound δ)

private theorem norm_phase_sub_one_le (τ : ℝ) (p : Nat.Primes) (a : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {k : ℂ} (hk : δ ≤ k.re) :
    ‖phase τ p a k - 1‖ ≤ phaseBound τ δ * (p.val : ℝ) ^ (-δ) := by
  let u : ℂ := (τ : ℂ) * Complex.I * localLog p a k
  let C : ℝ := |τ| * logBound δ
  let r : ℝ := (p.val : ℝ) ^ (-δ)
  have hlog : 0 ≤ logBound δ := by
    unfold logBound
    exact mul_nonneg zero_le_two
      (add_nonneg (inv_nonneg.mpr (sub_pos.mpr (twoDecay_lt_one hδ)).le) zero_le_one)
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) hlog
  have hr : r ≤ 1 := (primeDecay_le p hδ).trans (twoDecay_lt_one hδ).le
  have hu : ‖u‖ ≤ C * r := by
    simp only [u, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simpa only [C, r, mul_assoc] using
      mul_le_mul_of_nonneg_left (norm_localLog_le p a hδ hk) (abs_nonneg τ)
  have hue : ‖u‖ ≤ C := hu.trans (mul_le_of_le_one_right hC hr)
  change ‖Complex.exp u - 1‖ ≤ _
  calc
    _ ≤ ‖u‖ * Real.exp ‖u‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp u 1
    _ ≤ (C * r) * Real.exp C :=
      mul_le_mul hu (Real.exp_le_exp.mpr hue) (Real.exp_pos _).le
        ((norm_nonneg _).trans hu)
    _ = _ := by change (C * r) * Real.exp C = (C * Real.exp C) * r; ring

private def correctionTerm (τ : ℝ) (p : Nat.Primes) (a : ℕ) (k : ℂ) : ℂ :=
  (recipPrime p : ℂ) ^ (a + 1) * (phase τ p (a + 1) k - 1)

private def localCorrection (τ : ℝ) (p : Nat.Primes) (k : ℂ) : ℂ :=
  (1 - (recipPrime p : ℂ)) * ∑' a : ℕ, correctionTerm τ p a k

private def localFactor (τ : ℝ) (p : Nat.Primes) (k : ℂ) : ℂ :=
  1 + localCorrection τ p k

private def correctionMajorant (τ : ℝ) (p : Nat.Primes) (δ : ℝ) : ℝ :=
  phaseBound τ δ * (p.val : ℝ) ^ (-δ) * recipPrime p

private theorem norm_correctionTerm_le (τ : ℝ) (p : Nat.Primes) (a : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {k : ℂ} (hk : δ ≤ k.re) :
    ‖correctionTerm τ p a k‖ ≤ recipPrime p ^ a * correctionMajorant τ p δ := by
  rw [correctionTerm, norm_mul, norm_pow, Complex.norm_of_nonneg (recipPrime_pos p).le]
  calc
    _ ≤ recipPrime p ^ (a + 1) * (phaseBound τ δ * (p.val : ℝ) ^ (-δ)) :=
      mul_le_mul_of_nonneg_left (norm_phase_sub_one_le τ p (a + 1) hδ hk)
        (pow_nonneg (recipPrime_pos p).le _)
    _ = _ := by rw [correctionMajorant, pow_succ]; ring

private theorem hasSum_correctionMajorant (τ : ℝ) (p : Nat.Primes) (δ : ℝ) :
    HasSum (fun a : ℕ => recipPrime p ^ a * correctionMajorant τ p δ)
      ((1 - recipPrime p)⁻¹ * correctionMajorant τ p δ) :=
  (hasSum_geometric_of_lt_one (recipPrime_pos p).le (recipPrime_lt_one p)).mul_right _

private theorem norm_localCorrection_le (τ : ℝ) (p : Nat.Primes) {δ : ℝ} (hδ : 0 < δ)
    {k : ℂ} (hk : δ ≤ k.re) :
    ‖localCorrection τ p k‖ ≤ phaseBound τ δ * (p.val : ℝ) ^ (-1 - δ) := by
  have hq : 0 < 1 - recipPrime p := sub_pos.mpr (recipPrime_lt_one p)
  have hsum := tsum_of_norm_bounded (hasSum_correctionMajorant τ p δ)
    (fun a => norm_correctionTerm_le τ p a hδ hk)
  rw [localCorrection, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg hq.le]
  calc
    _ ≤ (1 - recipPrime p) * ((1 - recipPrime p)⁻¹ * correctionMajorant τ p δ) :=
      mul_le_mul_of_nonneg_left hsum hq.le
    _ = correctionMajorant τ p δ := by rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    _ = _ := by
      unfold correctionMajorant recipPrime
      rw [show -1 - δ = -δ + -1 by ring, Real.rpow_add (Nat.cast_pos.mpr p.property.pos),
        Real.rpow_neg_one, mul_assoc]

private theorem differentiableOn_localCorrection (τ : ℝ) (p : Nat.Primes) :
    DifferentiableOn ℂ (localCorrection τ p) (halfPlane 0) := by
  intro k hk
  have hk' : 0 < k.re := hk
  let δ := k.re / 2
  have hδ : 0 < δ := half_pos hk'
  have hδk : k ∈ halfPlane δ := half_lt_self hk'
  have hsub : halfPlane δ ⊆ halfPlane 0 := fun _ hx => hδ.trans hx
  have hterm (a : ℕ) : DifferentiableOn ℂ (correctionTerm τ p a) (halfPlane δ) := by
    have hlog := (differentiableOn_localLog p (a + 1)).mono hsub
    have hphase := ((differentiableOn_const _).mul hlog :
      DifferentiableOn ℂ (fun k => ((τ : ℂ) * Complex.I) * localLog p (a + 1) k)
        (halfPlane δ)).cexp
    exact (differentiableOn_const _).mul (hphase.sub (differentiableOn_const _))
  have hsum := Complex.differentiableOn_tsum_of_summable_norm
    (hasSum_correctionMajorant τ p δ).summable hterm (isOpen_halfPlane δ)
    (fun a w hw => norm_correctionTerm_le τ p a hδ (show δ < w.re from hw).le)
  have hlocal : DifferentiableOn ℂ (localCorrection τ p) (halfPlane δ) :=
    (differentiableOn_const _).mul hsum
  exact ((hlocal k hδk).differentiableAt ((isOpen_halfPlane δ).mem_nhds hδk)).differentiableWithinAt

private theorem analyticOnNhd_localFactor (τ : ℝ) (p : Nat.Primes) :
    AnalyticOnNhd ℂ (localFactor τ p) (halfPlane 0) :=
  ((differentiableOn_const _).add (differentiableOn_localCorrection τ p)).analyticOnNhd
    (isOpen_halfPlane 0)

private theorem localFactor_eq_tsum_phase (τ : ℝ) (p : Nat.Primes) {k : ℂ} (hk : 0 < k.re) :
    localFactor τ p k = (1 - (recipPrime p : ℂ)) *
      ∑' a : ℕ, (recipPrime p : ℂ) ^ a * phase τ p a k := by
  let q : ℂ := (recipPrime p : ℂ)
  let b (a : ℕ) : ℂ := q ^ a
  let d (a : ℕ) : ℂ := b a * (phase τ p a k - 1)
  have hq : ‖q‖ < 1 := by
    simp only [q, Complex.norm_of_nonneg (recipPrime_pos p).le]
    exact recipPrime_lt_one p
  have hb : HasSum b (1 - q)⁻¹ := hasSum_geometric_of_norm_lt_one hq
  have hd : Summable d := by
    apply (summable_nat_add_iff 1).mp
    exact Summable.of_norm_bounded (hasSum_correctionMajorant τ p k.re).summable
      (fun a => norm_correctionTerm_le τ p a hk le_rfl)
  have htail : (∑' a : ℕ, d a) = ∑' a : ℕ, correctionTerm τ p a k := by
    simpa only [d, b, q, phase_zero, sub_self, mul_zero, zero_add, correctionTerm]
      using hd.tsum_eq_zero_add
  have hsplit :
      (∑' a : ℕ, q ^ a * phase τ p a k) = (1 - q)⁻¹ + ∑' a : ℕ, d a := by
    have hsum := (hb.add hd.hasSum).tsum_eq
    simpa only [b, d, mul_sub, mul_one, add_sub_cancel] using hsum
  have hq' : 1 - q ≠ 0 := by
    intro h
    have heq : q = 1 := (sub_eq_zero.mp h).symm
    simp [heq] at hq
  change 1 + (1 - q) * (∑' a : ℕ, correctionTerm τ p a k) = _
  rw [hsplit, mul_add, mul_inv_cancel₀ hq', htail]

private theorem localFactor_ofReal (τ : ℝ) (p : Nat.Primes) {k : ℝ} (hk : 0 < k) :
    localFactor τ p (k : ℂ) =
      (1 - 1 / (p.val : ℂ)) *
        ∑' a : ℕ, (geometricSum p a k : ℂ) ^ ((τ : ℂ) * Complex.I) / (p.val : ℂ) ^ a := by
  rw [localFactor_eq_tsum_phase τ p (by simpa only [Complex.ofReal_re] using hk)]
  simp only [phase_ofReal τ p _ hk, recipPrime, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_pow, div_eq_mul_inv, mul_comm, mul_one]

/-- A common summable majorant for the prime-indexed corrections gives an analytic Euler product. -/
private theorem analyticOnNhd_prime_tprod_one_add
    {U : Set ℂ} (hU : IsOpen U) {d : Nat.Primes → ℂ → ℂ} {M : Nat.Primes → ℝ}
    (hd : ∀ p, DifferentiableOn ℂ (d p) U)
    (hM_nonneg : ∀ p, 0 ≤ M p) (hM_sum : Summable M)
    (hbound : ∀ p z, z ∈ U → ‖d p z‖ ≤ M p) :
    AnalyticOnNhd ℂ (fun z ↦ ∏' p : Nat.Primes, (1 + d p z)) U := by
  have hmajorant : Summable (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, M p) :=
    summable_finsetProd_of_summable_nonneg hM_nonneg hM_sum
  have hprod_bound : ∀ (s : Finset Nat.Primes) (z : ℂ), z ∈ U →
      ‖∏ p ∈ s, d p z‖ ≤ ∏ p ∈ s, M p := by
    intro s z hz
    calc
      ‖∏ p ∈ s, d p z‖ ≤ ∏ p ∈ s, ‖d p z‖ := Finset.norm_prod_le s (fun p ↦ d p z)
      _ ≤ ∏ p ∈ s, M p :=
        Finset.prod_le_prod₀ (fun p _ ↦ norm_nonneg (d p z)) (fun p _ ↦ hbound p z hz)
  have hseries : DifferentiableOn ℂ
      (fun z ↦ ∑' s : Finset Nat.Primes, ∏ p ∈ s, d p z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (F := fun s z ↦ ∏ p ∈ s, d p z) hmajorant
      (fun s ↦ DifferentiableOn.fun_finsetProd (u := s) (f := d) (fun p _ ↦ hd p))
      hU hprod_bound
  have hproduct : DifferentiableOn ℂ (fun z ↦ ∏' p : Nat.Primes, (1 + d p z)) U := by
    refine hseries.congr (fun z hz ↦ ?_)
    have hs : Summable (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, d p z) :=
      hmajorant.of_norm_bounded (fun s ↦ hprod_bound s z hz)
    exact tprod_one_add (f := fun p ↦ d p z) hs
  exact hproduct.analyticOnNhd hU

/-- The continued fixed-mode coefficient for an arbitrary real frequency. -/
def coefficient (τ : ℝ) (k : ℂ) : ℂ :=
  (∏' p : Nat.Primes, localFactor τ p k) / (1 + (τ : ℂ) * Complex.I * k)

/-- The exact prime Euler product and denominator on the positive real axis. -/
def realCoefficient (τ k : ℝ) : ℂ :=
  (∏' p : Nat.Primes, (1 - 1 / (p.val : ℂ)) *
    ∑' a : ℕ, (geometricSum p a k : ℂ) ^ ((τ : ℂ) * Complex.I) / (p.val : ℂ) ^ a) /
      (1 + (τ : ℂ) * Complex.I * (k : ℂ))

private theorem analyticOnNhd_primeProduct (τ : ℝ) :
    AnalyticOnNhd ℂ (fun k ↦ ∏' p : Nat.Primes, localFactor τ p k) (halfPlane 0) := by
  have hcorrection (p : Nat.Primes) :
      DifferentiableOn ℂ (localCorrection τ p) (halfPlane 0) := by
    have hfactor := (analyticOnNhd_localFactor τ p).differentiableOn
    have hone : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (halfPlane 0) :=
      differentiableOn_const 1
    simpa only [localFactor, add_sub_cancel_left] using hfactor.fun_sub hone
  intro k hk
  have hk' : 0 < k.re := hk
  let δ := k.re / 2
  have hδ : 0 < δ := half_pos hk'
  have hkδ : k ∈ halfPlane δ := half_lt_self hk'
  have hsub : halfPlane δ ⊆ halfPlane 0 := fun _ hz ↦ hδ.trans hz
  let M (p : Nat.Primes) := phaseBound τ δ * (p.val : ℝ) ^ (-1 - δ)
  have hsum : Summable M :=
    (Nat.Primes.summable_rpow.mpr (by linarith : -1 - δ < -1)).mul_left _
  have hbound (p : Nat.Primes) (z : ℂ) (hz : z ∈ halfPlane δ) :
      ‖localCorrection τ p z‖ ≤ M p :=
    norm_localCorrection_le τ p hδ (show δ < z.re from hz).le
  have hnonneg (p : Nat.Primes) : 0 ≤ M p :=
    (norm_nonneg _).trans (hbound p k hkδ)
  have hproduct := analyticOnNhd_prime_tprod_one_add (isOpen_halfPlane δ)
    (fun p ↦ (hcorrection p).mono hsub) hnonneg hsum hbound
  exact hproduct k hkδ

private theorem coefficientDenominator_ne_zero (τ : ℝ) {k : ℂ} (hk : k ∈ halfPlane 0) :
    (1 + (τ : ℂ) * Complex.I * k) ≠ 0 := by
  intro h
  have him : τ * k.re = 0 := by
    simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using congrArg Complex.im h
  have hτ : τ = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt (show 0 < k.re from hk))
  simp [hτ] at h

private theorem analyticOnNhd_coefficient (τ : ℝ) :
    AnalyticOnNhd ℂ (coefficient τ) (halfPlane 0) := by
  have hden : DifferentiableOn ℂ (fun k : ℂ ↦ 1 + (τ : ℂ) * Complex.I * k)
      (halfPlane 0) := by
    have hone : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (halfPlane 0) :=
      differentiableOn_const 1
    exact hone.add (differentiableOn_id.const_mul _)
  exact (analyticOnNhd_primeProduct τ).div (hden.analyticOnNhd (isOpen_halfPlane 0))
    (fun _ hk ↦ coefficientDenominator_ne_zero τ hk)

private theorem coefficient_ofReal (τ : ℝ) {k : ℝ} (hk : 0 < k) :
    coefficient τ (k : ℂ) = realCoefficient τ k := by
  simp only [coefficient, realCoefficient, localFactor_ofReal τ _ hk]

/-- The continued complex main term at finite `N`. -/
def mainTerm (τ : ℝ) (N : ℕ) (k : ℂ) : ℂ :=
  Complex.exp ((τ : ℂ) * Complex.I * k * (Real.log (N : ℝ) : ℂ)) * coefficient τ k

private theorem analyticOnNhd_mainTerm (τ : ℝ) (N : ℕ) :
    AnalyticOnNhd ℂ (mainTerm τ N) (halfPlane 0) := by
  have hlinear : DifferentiableOn ℂ
      (fun k : ℂ ↦ (τ : ℂ) * Complex.I * k * (Real.log (N : ℝ) : ℂ)) (halfPlane 0) :=
    (differentiableOn_id.const_mul _).mul_const _
  exact (hlinear.cexp.analyticOnNhd (isOpen_halfPlane 0)).mul (analyticOnNhd_coefficient τ)

private theorem mainTerm_ofReal (τ : ℝ) (N : ℕ) {k : ℝ} (hk : 0 < k) :
    mainTerm τ N (k : ℂ) =
      Complex.exp ((τ : ℂ) * Complex.I * (k : ℂ) * (Real.log (N : ℝ) : ℂ)) *
        realCoefficient τ k := by
  rw [mainTerm, coefficient_ofReal τ hk]

/-- The coefficient and the rotated main term agree with their real formulas
at every positive real exponent and are holomorphic on the open right half-plane. -/
theorem fixed_mode_analytic_continuation (τ : ℝ) (N : ℕ) (_hN : 0 < N) :
    AnalyticOnNhd ℂ (coefficient τ) (halfPlane 0) ∧
    AnalyticOnNhd ℂ (mainTerm τ N) (halfPlane 0) ∧
    (∀ k : ℝ, 0 < k → coefficient τ (k : ℂ) = realCoefficient τ k) ∧
    (∀ k : ℝ, 0 < k → mainTerm τ N (k : ℂ) =
      Complex.exp ((τ : ℂ) * Complex.I * (k : ℂ) * (Real.log (N : ℝ) : ℂ)) *
        realCoefficient τ k) :=
  ⟨analyticOnNhd_coefficient τ, analyticOnNhd_mainTerm τ N,
    fun _ hk ↦ coefficient_ofReal τ hk, fun _ hk ↦ mainTerm_ofReal τ N hk⟩

end

end D5.S3.Arith.Divisors.HymanDivisorSumAnalyticContinuation
