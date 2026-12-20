/- GID: D5/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy
   mirror-E: none(waiver:analytic-explicit-formula)
   anchors: []
   utility: none
   digest: The positive-prime series in the full Montgomery formula has a uniform mean-square upper bound. -/

import D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false

namespace D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy

open D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
open D5.S3.Weil.DirichletPolynomialMeanSquare
open D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare
open Finset Filter MeasureTheory Set
open scoped ArithmeticFunction Topology BigOperators

noncomputable section

private def weight (x : ℝ) (n : ℕ) : ℝ :=
  min ((n : ℝ) / x) (x / (n : ℝ))

private def mass (x : ℝ) (n : ℕ) : ℝ :=
  Λ n ^ 2 * (weight x n ^ 2 * max 1 (x / n))

private theorem mass_nonneg (x : ℝ) (n : ℕ) : 0 ≤ mass x n := by
  unfold mass
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)))

private theorem subset_mangoldt_mass (s : Finset ℕ) {y : ℝ} (hy : 0 ≤ y)
    (hs : ∀ n ∈ s, (n : ℝ) ≤ y) :
    (∑ n ∈ s, Λ n) ≤ (Real.log 4 + 4) * y := by
  apply le_trans _ (Chebyshev.psi_le_const_mul_self hy)
  rw [Chebyshev.psi_eq_sum_Icc]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg)
  intro n hn
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff hy).mpr (hs n hn)⟩

private theorem mass_head (s : Finset ℕ) {x : ℝ} (hx : 1 ≤ x)
    (hs : ∀ n ∈ s, (n : ℝ) ≤ x) :
    (∑ n ∈ s, mass x n) ≤ (Real.log 4 + 4) * x * Real.log (2*x) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  rw [mul_comm _ (Real.log (2*x))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (subset_mangoldt_mass s hx0.le hs) hlog)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hz : n = 0
  · subst n
    simp [mass]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hnx : (n : ℝ) / x ≤ 1 := (div_le_one hx0).mpr (hs n hn)
  have hxn : 1 ≤ x / (n : ℝ) := (le_div_iff₀ hn0).mpr (by simpa using hs n hn)
  have hmax : Real.log n ≤ Real.log (2*x) :=
    Real.log_le_log hn0 (by linarith [hs n hn])
  have hw : weight x n ^ 2 * max 1 (x / (n : ℝ)) = (n : ℝ) / x := by
    rw [weight, min_eq_left (hnx.trans hxn), max_eq_right hxn]
    field_simp
  unfold mass
  rw [hw]
  refine (mul_le_of_le_one_right (sq_nonneg _) hnx).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right
    (ArithmeticFunction.vonMangoldt_le_log.trans hmax) ArithmeticFunction.vonMangoldt_nonneg

private theorem mass_shell (s : Finset ℕ) {x : ℝ} (hx : 1 ≤ x) (k : ℕ)
    (hs : ∀ n ∈ s, (2 : ℝ) ^ k * x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * (2 ^ k * x)) :
    (∑ n ∈ s, mass x n) ≤
      (2 * (Real.log 4 + 4) * x * Real.log (2*x)) * ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
  let q : ℝ := 2 ^ k * x
  have hx0 : 0 < x := by linarith
  have hxq : x ≤ q := by
    dsimp [q]
    exact le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num))
  have hq0 : 0 < q := hx0.trans_le hxq
  have hlog : 0 ≤ Real.log (2*q) := Real.log_nonneg (by linarith)
  have hcap : 0 ≤ Real.log (2*q) * (x/q)^2 := mul_nonneg hlog (sq_nonneg _)
  calc
    _ ≤ (Real.log (2*q) * (x/q)^2) * ((Real.log 4 + 4) * (2*q)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (subset_mangoldt_mass s (by positivity) (fun n hn => (hs n hn).2)) hcap)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hpos : 0 < (n : ℝ) := hq0.trans (hs n hn).1
      have hm := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have hml := ArithmeticFunction.vonMangoldt_le_log (n := n)
      have hmax := Real.log_le_log hpos (hs n hn).2
      have hw : weight x n ≤ x/q :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_left hx0.le hq0 (hs n hn).1.le)
      have hw0 : 0 ≤ weight x n :=
        le_min (div_nonneg hpos.le hx0.le) (div_nonneg hx0.le hpos.le)
      have hr : x / (n : ℝ) ≤ 1 := (div_le_one hpos).mpr (hxq.trans (hs n hn).1.le)
      rw [mass, max_eq_left hr, mul_one]
      calc
        _ ≤ (Real.log (2*q) * Λ n) * (x/q)^2 := by
          refine mul_le_mul ?_ (by gcongr) (sq_nonneg _) (by positivity)
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hml.trans hmax) hm
        _ = _ := by ring
    _ ≤ (((k : ℝ) + 1) * Real.log (2*x) * (x/q)^2) *
        ((Real.log 4 + 4) * (2*q)) := by
      have hlogq : Real.log (2*q) ≤ ((k : ℝ) + 1) * Real.log (2*x) := by
        rw [show 2*q = (2 : ℝ)^k * (2*x) by dsimp [q]; ring,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have h2 : Real.log 2 ≤ Real.log (2*x) := Real.log_le_log (by norm_num) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)]
      have hA : 0 ≤ Real.log 4 + 4 := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlogq (sq_nonneg _))
        (mul_nonneg hA (by positivity))
    _ = _ := by
      have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [div_pow, div_pow, one_pow]
      dsimp [q]
      field_simp

private theorem mass_bound (s : Finset ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ s, mass x n) ≤ 9 * (Real.log 4 + 4) * x * Real.log (2*x) := by
  classical
  let B := (Real.log 4 + 4) * x * Real.log (2*x)
  let c (k : ℕ) : ℝ := ((k : ℝ) + 1) * (1/2 : ℝ)^k
  let below (k : ℕ) : Finset ℕ := s.filter fun n : ℕ => (n : ℝ) ≤ 2^k*x
  have hx0 : 0 < x := by linarith
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hsum : HasSum c 4 := by
    have hk := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2 : ℝ)) (by norm_num)
    have hg := hasSum_geometric_two
    convert hk.add hg using 1
    · ext k
      dsimp [c]
      ring
    · norm_num
  have hpartial (k : ℕ) :
      (∑ n ∈ below k, mass x n) ≤ B + 2*B * ∑ j ∈ range k, c j := by
    induction k with
    | zero =>
      simpa only [below, pow_zero, one_mul, range_zero, sum_empty, mul_zero, add_zero, B]
        using mass_head (s.filter fun n : ℕ => (n : ℝ) ≤ x) hx (fun n hn => (mem_filter.mp hn).2)
    | succ k ih =>
      let shell := (below (k+1)).filter fun n : ℕ => ¬ (n : ℝ) ≤ (2 : ℝ)^k*x
      have hlower : (2 : ℝ)^k*x ≤ (2 : ℝ)^(k+1)*x := by
        rw [pow_succ]
        nlinarith [show 0 ≤ (2 : ℝ)^k*x by positivity]
      have hsplit : (below (k+1)).filter (fun n : ℕ => (n : ℝ) ≤ (2 : ℝ)^k*x) = below k := by
        ext n
        simp only [below, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlower⟩, h.2⟩⟩
      have hsh : ∀ n ∈ shell, (2 : ℝ)^k*x < (n : ℝ) ∧ (n : ℝ) ≤ 2*(2^k*x) := by
        intro n hn
        simp only [shell, below, mem_filter, not_le] at hn
        refine ⟨hn.2, hn.1.2.trans ?_⟩
        exact le_of_eq (by rw [pow_succ]; ring)
      have hb := mass_shell shell hx k hsh
      calc
        _ = (∑ n ∈ below k, mass x n) + (∑ n ∈ shell, mass x n) := by
          rw [← hsplit]
          symm
          exact sum_filter_add_sum_filter_not (below (k+1))
            (fun n : ℕ => (n : ℝ) ≤ (2 : ℝ)^k*x) (mass x)
        _ ≤ (B + 2*B * ∑ j ∈ range k, c j) + (2*B * c k) := by
          apply add_le_add ih
          simpa [B, c, mul_assoc] using hb
        _ = _ := by rw [sum_range_succ]; ring
  let k : ℕ := s.sup id
  have hk : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
  have hbelow : below k = s := filter_eq_self.mpr fun n hn => by
    have hn' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_sup (f := id) hn)
    exact (hn'.trans hk.le).trans (le_mul_of_one_le_right (by positivity) hx)
  have hc : ∑ j ∈ range k, c j ≤ 4 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum _ fun j _ => by dsimp [c]; positivity
  calc
    _ = _ := by rw [hbelow]
    _ ≤ B + 2*B * ∑ j ∈ range k, c j := hpartial k
    _ ≤ B + 2*B * 4 := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) hB))
    _ = _ := by dsimp [B]; ring

private theorem prime_coefficient_square (x : ℝ) (n : ℕ) :
    ‖positivePrimeTerm x 0 n‖ ^ 2 = Λ n ^ 2 * weight x n ^ 2 / n := by
  rw [positivePrimeTerm]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change ((Λ n / Real.sqrt n) * weight x n) ^ 2 = _
  rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_mul_eq_mul_div]

private theorem scaled_square_le_mass (x : ℝ) (n : ℕ) :
    x * ‖positivePrimeTerm x 0 n‖ ^ 2 ≤ mass x n := by
  rw [prime_coefficient_square, mass]
  calc
    _ = Λ n ^ 2 * (weight x n ^ 2 * (x / (n : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)) (sq_nonneg _)

private theorem index_square_le_mass (x : ℝ) (n : ℕ) :
    (n : ℝ) * ‖positivePrimeTerm x 0 n‖ ^ 2 ≤ mass x n := by
  by_cases hn : n = 0
  · subst n
    simpa using mass_nonneg x 0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [prime_coefficient_square, ← mul_div_assoc, mul_comm (n : ℝ),
    mul_div_assoc, div_self hn', mul_one, mass]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))

private theorem weighted_coefficient_bound {x T : ℝ} (hx : 1 ≤ x) (hT : 0 ≤ T) :
    Summable (fun n : ℕ => (T + n) * ‖positivePrimeTerm x 0 n‖ ^ 2) ∧
    (∑' n : ℕ, (T + n) * ‖positivePrimeTerm x 0 n‖ ^ 2) ≤
      9 * (Real.log 4 + 4) * (T + x) * Real.log (2*x) := by
  have hx0 : 0 < x := by linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ (T + n) * ‖positivePrimeTerm x 0 n‖ ^ 2 := fun n =>
    mul_nonneg (add_nonneg hT (Nat.cast_nonneg n)) (sq_nonneg _)
  have hfinite (s : Finset ℕ) :
      (∑ n ∈ s, (T + n) * ‖positivePrimeTerm x 0 n‖ ^ 2) ≤
        9 * (Real.log 4 + 4) * (T + x) * Real.log (2*x) := by
    have hTx : 0 ≤ T / x + 1 := add_nonneg (div_nonneg hT hx0.le) zero_le_one
    calc
      _ ≤ ∑ n ∈ s, (T / x + 1) * mass x n := by
        apply sum_le_sum
        intro n _
        rw [add_mul, add_mul, one_mul]
        apply add_le_add _ (index_square_le_mass x n)
        have hscale := mul_le_mul_of_nonneg_left (scaled_square_le_mass x n) (div_nonneg hT hx0.le)
        simpa only [← mul_assoc, div_mul_cancel₀ _ hx0.ne'] using hscale
      _ ≤ (T / x + 1) * (9 * (Real.log 4 + 4) * x * Real.log (2*x)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (mass_bound s hx) hTx
      _ = _ := by field_simp
  exact ⟨summable_of_sum_le hnonneg hfinite, Real.tsum_le_of_sum_le hnonneg hfinite⟩

private theorem sum_positive_indices {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ range N, f (n + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]

private theorem polynomial_tendsto (a : ℕ → ℂ) (t : ℝ) (ha : Summable fun n => ‖a (n + 1)‖) :
    Tendsto (fun N => polynomial N a t) atTop
      (𝓝 (∑' n : ℕ, a (n + 1) * phase (-Real.log (n + 1 : ℕ)) t)) := by
  have hs : Summable fun n : ℕ => a (n + 1) * phase (-Real.log (n + 1 : ℕ)) t := by
    apply Summable.of_norm
    simpa [norm_mul, norm_phase] using ha
  convert hs.hasSum.tendsto_sum_nat using 1
  ext N
  exact sum_positive_indices _ N

private theorem infinite_mean_square (a : ℕ → ℂ) {T : ℝ} (hT : 2 ≤ T)
    (ha : Summable fun n => ‖a (n + 1)‖)
    (he : Summable fun n : ℕ => (T + n) * ‖a n‖ ^ 2) :
    (∫ t in (0 : ℝ)..T, ‖∑' n : ℕ, a (n + 1) * phase (-Real.log (n + 1 : ℕ)) t‖ ^ 2) ≤
      32 * Real.pi * ∑' n : ℕ, (T + n) * ‖a n‖ ^ 2 := by
  let B := ∑' n : ℕ, ‖a (n + 1)‖
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  have hT0 : 0 ≤ T := by linarith
  have hbnd (N : ℕ) (t : ℝ) : ‖polynomial N a t‖ ≤ B := by
    unfold polynomial
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, norm_phase, mul_one]
    calc
      _ = ∑ n ∈ Finset.range N, ‖a (n + 1)‖ := sum_positive_indices _ N
      _ ≤ B := ha.sum_le_tsum _ fun n _ => norm_nonneg _
  have hlim :
      Tendsto (fun N => ∫ t in (0 : ℝ)..T, ‖polynomial N a t‖ ^ 2) atTop
        (𝓝 (∫ t in (0 : ℝ)..T,
          ‖∑' n : ℕ, a (n + 1) * phase (-Real.log (n + 1 : ℕ)) t‖ ^ 2)) := by
    simp only [intervalIntegral.integral_of_le hT0]
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => B ^ 2)
    · intro N
      have hc : Continuous (fun t : ℝ => ‖polynomial N a t‖ ^ 2) := by
        unfold polynomial phase
        fun_prop
      exact hc.aestronglyMeasurable
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · intro N
      exact Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        gcongr
        exact hbnd N t
    · exact Eventually.of_forall fun t => ((polynomial_tendsto a t ha).norm).pow 2
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun N => (length_weighted_mean_square N a hT).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact he.sum_le_tsum _ fun n _ => mul_nonneg (by positivity) (sq_nonneg _)

/-- The positive log-prime term has a uniform length-weighted mean-square bound. -/
theorem positive_prime_mean_square {x T : ℝ} (hx : 1 ≤ x) (hT : 2 ≤ T) :
    (∫ t in (0 : ℝ)..T, ‖∑' n : ℕ, positivePrimeTerm x t n‖ ^ 2) ≤
      288 * Real.pi * (Real.log 4 + 4) * (T+x) * Real.log (2*x) := by
  have hcoeff := (full_montgomery_explicit_formula x 0 hx).2.1
  have hw := weighted_coefficient_bound hx (show 0 ≤ T by linarith)
  have hbound := infinite_mean_square (positivePrimeTerm x 0) hT
    ((summable_nat_add_iff 1).mpr hcoeff) hw.1
  have hphase (t : ℝ) (n : ℕ) :
      positivePrimeTerm x 0 n * phase (-Real.log (n : ℝ)) t = positivePrimeTerm x t n := by
    rw [positivePrimeTerm, positivePrimeTerm, phase]
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_neg]
    congr 2
    ring
  simp_rw [hphase] at hbound
  have hsum (t : ℝ) : (∑' n : ℕ, positivePrimeTerm x t (n+1)) =
      ∑' n : ℕ, positivePrimeTerm x t n := by
    rw [(Summable.of_norm (full_montgomery_explicit_formula x t hx).2.1).tsum_eq_zero_add]
    simp [positivePrimeTerm]
  simp_rw [hsum] at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ (32 * Real.pi) * (9 * (Real.log 4 + 4) * (T + x) * Real.log (2*x)) :=
      mul_le_mul_of_nonneg_left hw.2 (by positivity)
    _ = _ := by ring
end
end D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy
