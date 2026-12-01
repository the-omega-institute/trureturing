import D5.S3.Arith.Robin.GronwallAbundant.Local
import D5.S3.Arith.Robin.ActualRobinClockCovariance
import D5.S3.Arith.Robin.EulerLayerRootCorrection
import D5.S3.Weil.Mertens.Cryptids.Schoenfeld
import D5.S3.Weil.Mertens.PsiPowerExcursionsScratch
import D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Sqrt

/-! The slope of the Robin log score across the insertion of one prime. -/

open Filter Set
open scoped BigOperators Interval Topology

namespace D5.S3.Arith.Robin.PrimorialRobinSlope

open GronwallAbundant (gronwallQ)
open PrimeFiberPropagation (divisorRatio divisorRatio_pos)
open ActualRobinClockCovariance (g activationDensity g_has_deriv_at)
open D5.S3.Arith.ExponentExchange.IntegerSwap
open D5.S3.Arith.RobinExponentSwap (reciprocalGeomSum)

noncomputable section

set_option autoImplicit false

/-- The lower primorial consists of the primes strictly below the cutoff. -/
def primorialBefore (p : ℕ) : ℕ := primorial (p - 1)

/-- The literal Robin log-score slope at a prime cutoff. -/
def slope (p : ℕ) : ℝ :=
  (Real.log (gronwallQ (primorial p)) - Real.log (gronwallQ (primorialBefore p))) /
    Real.log (p : ℝ)

private theorem primorial_step {p : ℕ} (hp : p.Prime) :
    primorial p = primorialBefore p * p := by
  cases p with
  | zero => exact (hp.ne_zero rfl).elim
  | succ k =>
    have hp' : (k + 1).Prime := hp
    change primorial (k + 1) = primorial k * (k + 1)
    rw [primorial_eq_prod_primesLE (k + 1), Nat.primesLE_succ, ite_eq_left hp',
      Finset.prod_insert (Nat.notMem_primesLE k), ← primorial_eq_prod_primesLE,
      mul_comm]

theorem primorialBefore_eq_div {p : ℕ} (hp : p.Prime) :
    primorialBefore p = primorial p / p := by
  rw [primorial_step hp, mul_comm (primorialBefore p) p, Nat.mul_div_cancel_left _ hp.pos]

/-- The real form of the lower primorial's log size at cutoff `x`. -/
def lowerLog (x : ℝ) : ℝ := Chebyshev.theta x - Real.log x

private theorem log_primorial_size (p : ℕ) :
    Real.log (primorial p : ℝ) = Chebyshev.theta (p : ℝ) := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]

private theorem log_primorialBefore {p : ℕ} (hp : p.Prime) :
    Real.log (primorialBefore p : ℝ) = lowerLog p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hprev : 0 < primorialBefore p := primorial_pos (p - 1)
  have hprev0 : (0 : ℝ) < primorialBefore p := by exact_mod_cast hprev
  have h := log_primorial_size p
  rw [primorial_step hp, Nat.cast_mul, Real.log_mul hprev0.ne' hp0.ne'] at h
  unfold lowerLog
  linarith only [h]

private theorem divisorRatio_primorial_step {p : ℕ} (hp : p.Prime) :
    divisorRatio (primorial p) =
      divisorRatio (primorialBefore p) * (1 + 1 / (p : ℝ)) := by
  have hcop : p.Coprime (primorialBefore p) :=
    hp.coprime_iff_not_dvd.mpr fun h =>
      (show ¬p ≤ p - 1 by have := hp.pos; omega)
        (hp.dvd_primorial_iff.mp h)
  have hgeom : reciprocalGeomSum (p : ℝ) 1 = 1 + 1 / (p : ℝ) := by
    norm_num [reciprocalGeomSum, Finset.sum_range_succ, one_div]
  have hfactor : divisorRatio p = 1 + 1 / (p : ℝ) := by
    simpa only [divisorRatio, pow_one, hgeom] using normalized_sigma_prime_pow hp 1
  have hmul :
      divisorRatio (primorialBefore p * p) = divisorRatio (primorialBefore p) * divisorRatio p :=
    normalized_sigma_mul hcop.symm
  rw [primorial_step hp, hmul, hfactor]

private theorem log_gronwallQ {n : ℕ} (hn : n ≠ 0) (hlog : 1 < Real.log (n : ℝ)) :
    Real.log (gronwallQ n) =
      Real.log (divisorRatio n) - Real.log (Real.log (Real.log (n : ℝ))) := by
  have hQ : gronwallQ n = divisorRatio n / Real.log (Real.log (n : ℝ)) := by
    simp only [gronwallQ, divisorRatio, div_div]
  rw [hQ, Real.log_div (divisorRatio_pos hn).ne' (Real.log_pos hlog).ne']

private theorem integral_g {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∫ t in a..b, g t) = Real.log (Real.log b) - Real.log (Real.log a) := by
  simpa only [g, one_div, div_eq_mul_inv, mul_inv_rev, mul_comm, one_mul] using
    integral_inv_div_log ha hb

/-- Exact finite identity on consecutive squarefree primorials. -/
theorem slope_eq_euler_sub_integral {p : ℕ} (hp : p.Prime) (hL : 1 < lowerLog p) :
    slope p =
      Real.log (1 + 1 / (p : ℝ)) / Real.log (p : ℝ) -
        (∫ t in lowerLog p..(lowerLog p + Real.log (p : ℝ)), g t) / Real.log (p : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp := Real.log_pos hp1
  have hLlog : 1 < Real.log (primorialBefore p : ℝ) := by
    rwa [log_primorialBefore hp]
  have htheta : Chebyshev.theta (p : ℝ) = lowerLog p + Real.log (p : ℝ) := by
    unfold lowerLog
    ring
  have hPlog : 1 < Real.log (primorial p : ℝ) := by
    rw [log_primorial_size, htheta]
    linarith only [hL, hlogp]
  have hprev : primorialBefore p ≠ 0 := primorial_ne_zero (p - 1)
  have hgain : 0 < 1 + 1 / (p : ℝ) := by positivity
  rw [slope, log_gronwallQ (primorial_ne_zero p) hPlog, log_gronwallQ hprev hLlog,
    divisorRatio_primorial_step hp, Real.log_mul (divisorRatio_pos hprev).ne' hgain.ne',
    log_primorial_size, htheta, log_primorialBefore hp,
    integral_g hL (by linarith only [hL, hlogp])]
  ring

private theorem hasDerivAt_loglog {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun z : ℝ => Real.log (Real.log z)) (g t) t := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  simpa only [g, one_div, div_eq_mul_inv, mul_inv_rev, mul_comm, one_mul] using
    Real.hasDerivAt_log_log ht0.ne' ht.ne' (by linarith only [ht] : t ≠ -1)

private theorem mean_value_g {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    ∃ ξ ∈ Icc a b, (∫ t in a..b, g t) / (b - a) = g ξ := by
  obtain ⟨ξ, hξ, hvalue⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => Real.log (Real.log t)) g hab
    (fun t ht => (hasDerivAt_loglog (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_loglog (ha.trans ht.1))
  rw [integral_g ha (ha.trans hab)]
  exact ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, hvalue.symm⟩

private theorem density_secant_ordered {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∃ u ∈ Icc a b, g a - g b = activationDensity u * (b - a) := by
  rcases hab.eq_or_lt with heq | hab
  · subst b
    exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  obtain ⟨u, hu, hvalue⟩ := exists_hasDerivAt_eq_slope g (fun t => -activationDensity t) hab
    (fun t ht => (g_has_deriv_at (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => g_has_deriv_at (ha.trans ht.1))
  have hmul := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hvalue
  exact ⟨u, ⟨hu.1.le, hu.2.le⟩, by nlinarith only [hmul]⟩

private theorem density_secant {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    ∃ u ∈ uIcc x y, g x - g y = activationDensity u * (y - x) := by
  rcases le_total x y with hxy | hyx
  · simpa only [uIcc_of_le hxy] using density_secant_ordered hx hxy
  · obtain ⟨u, hu, heq⟩ := density_secant_ordered hy hyx
    refine ⟨u, ?_, by nlinarith only [heq]⟩
    rwa [uIcc_comm x y, uIcc_of_le hyx]

private theorem euler_error {x : ℝ} (hx : 0 < x) :
    |x ^ 2 * (Real.log (1 + 1 / x) - 1 / x)| ≤ 1 := by
  have hpos : 0 < 1 + 1 / x := by positivity
  have hupper : Real.log (1 + 1 / x) ≤ 1 / x := by
    linarith only [Real.log_le_sub_one_of_pos hpos]
  have hlower := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hpos) (sq_nonneg x)
  have hcancel : x ^ 2 * (1 / x) = x := by
    field_simp [hx.ne'] <;> ring
  have hlowerValue : x ^ 2 * (1 - (1 + 1 / x)⁻¹) = x - x / (x + 1) := by
    field_simp [hx.ne', hpos.ne', show x + 1 ≠ 0 by positivity]
    <;> ring
  have hfrac : x / (x + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [hlowerValue] at hlower
  rw [abs_le, mul_sub, hcancel]
  constructor
  · linarith only [hlower, hfrac]
  · linarith only [mul_le_mul_of_nonneg_left hupper (sq_nonneg x), hcancel]

private def integralSlope (x L : ℝ) : ℝ :=
  Real.log (1 + 1 / x) / Real.log x -
    (∫ t in L..(L + Real.log x), g t) / Real.log x

private theorem mean_value_comparison {x L : ℝ} (hx : 1 < x) (hL : 1 < L) :
    ∃ ξ ∈ Icc L (L + Real.log x), ∃ u ∈ uIcc x ξ,
      x ^ 2 * Real.log x * integralSlope x L =
        (x ^ 2 * Real.log x * activationDensity u) * (ξ - x) +
          x ^ 2 * (Real.log (1 + 1 / x) - 1 / x) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hl := Real.log_pos hx
  obtain ⟨ξ, hξ, hmean⟩ := mean_value_g hL (show L < L + Real.log x by linarith)
  rw [add_sub_cancel_left] at hmean
  obtain ⟨u, hu, hsecant⟩ := density_secant hx (hL.trans_le hξ.1)
  refine ⟨ξ, hξ, u, hu, ?_⟩
  have hg : Real.log x * g x = 1 / x := by
    unfold g
    field_simp [hx0.ne', hl.ne'] <;> ring
  rw [integralSlope, hmean,
    mul_assoc (x ^ 2 * Real.log x) (activationDensity u) (ξ - x), ← hsecant]
  calc
    _ = x ^ 2 * (Real.log (1 + 1 / x) - Real.log x * g ξ) := by
      field_simp [hl.ne']
      <;> ring
    _ = _ := by rw [← hg]; ring

private theorem density_scale_tendsto {u : ℝ → ℝ}
    (hu : Tendsto (fun x => u x / x) atTop (𝓝 1)) :
    Tendsto (fun x => x ^ 2 * Real.log x * activationDensity (u x)) atTop (𝓝 1) := by
  have huTop : Tendsto u atTop atTop := by
    refine (Filter.Tendsto.atTop_mul_pos one_pos tendsto_id hu).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change x * (u x / x) = u x
    field_simp [hx.ne'] <;> ring
  have hlogu := Real.tendsto_log_atTop.comp huTop
  have hlogRatioZero : Tendsto (fun x => Real.log (u x / x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hu)
  have hlogRatio : Tendsto (fun x => Real.log (u x) / Real.log x) atTop (𝓝 1) := by
    have hsmall := hlogRatioZero.div_atTop Real.tendsto_log_atTop
    refine (by simpa only [zero_add] using hsmall.add_const (1 : ℝ) :
      Tendsto (fun x => Real.log (u x / x) / Real.log x + 1) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), huTop.eventually_gt_atTop 1] with x hx hu1
    have hx0 := (lt_trans zero_lt_one hx).ne'
    have hu0 := (lt_trans zero_lt_one hu1).ne'
    rw [Real.log_div hu0 hx0]
    field_simp [(Real.log_pos hx).ne']
    <;> ring
  have hden : Tendsto (fun x => (u x / x) ^ 2 * (Real.log (u x) / Real.log x))
      atTop (𝓝 1) := by
    simpa only [one_pow, one_mul] using (hu.pow 2).mul hlogRatio
  have hnum : Tendsto (fun x => (Real.log (u x))⁻¹ + 1) atTop (𝓝 1) := by
    simpa only [zero_add, Pi.inv_apply, Function.comp_apply] using
      hlogu.inv_tendsto_atTop.add_const (1 : ℝ)
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), huTop.eventually_gt_atTop 1] with x hx hu1
  change ((Real.log (u x))⁻¹ + 1) / ((u x / x) ^ 2 * (Real.log (u x) / Real.log x)) =
    x ^ 2 * Real.log x * activationDensity (u x)
  unfold activationDensity
  field_simp [(lt_trans zero_lt_one hx).ne', (lt_trans zero_lt_one hu1).ne',
    (Real.log_pos hx).ne', (Real.log_pos hu1).ne']
  <;> ring

/-- The scaled literal slope is the signed theta error with a positive
coefficient tending to one and an additive error bounded by three log p. -/
theorem slope_signed_asymptotic :
    ∃ A : ℕ → ℝ, Tendsto A atTop (𝓝 1) ∧
      ∀ᶠ p : ℕ in atTop, p.Prime →
        0 < A p ∧
          |(p : ℝ) ^ 2 * Real.log (p : ℝ) * slope p -
            A p * (Chebyshev.theta (p : ℝ) - (p : ℝ))| ≤ 3 * Real.log (p : ℝ) := by
  classical
  have htheta := EulerLayerRootCorrection.prime_number_limits.2
  have hLratio : Tendsto (fun x : ℝ => lowerLog x / x) atTop (𝓝 1) := by
    simpa only [lowerLog, sub_div, sub_zero, id_eq] using
      htheta.sub Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hLtop : Tendsto lowerLog atTop atTop := by
    refine (Filter.Tendsto.atTop_mul_pos one_pos tendsto_id hLratio).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change x * (lowerLog x / x) = lowerLog x
    field_simp [hx.ne'] <;> ring
  have hchoice (x : ℝ) : ∃ w : ℝ × ℝ, 1 < x → 1 < lowerLog x →
      w.1 ∈ Icc (lowerLog x) (Chebyshev.theta x) ∧ w.2 ∈ uIcc x w.1 ∧
        x ^ 2 * Real.log x * integralSlope x (lowerLog x) =
          (x ^ 2 * Real.log x * activationDensity w.2) * (w.1 - x) +
            x ^ 2 * (Real.log (1 + 1 / x) - 1 / x) := by
    by_cases h : 1 < x ∧ 1 < lowerLog x
    · obtain ⟨ξ, hξ, u, hu, heq⟩ := mean_value_comparison h.1 h.2
      exact ⟨(ξ, u), fun _ _ => ⟨by simpa only [lowerLog, sub_add_cancel] using hξ, hu, heq⟩⟩
    · exact ⟨(0, 0), fun hx hL => (h ⟨hx, hL⟩).elim⟩
  choose w hw using hchoice
  let ξ : ℝ → ℝ := fun x => (w x).1
  let u : ℝ → ℝ := fun x => (w x).2
  let A : ℝ → ℝ := fun x => x ^ 2 * Real.log x * activationDensity (u x)
  have hlate : ∀ᶠ x : ℝ in atTop,
      ξ x ∈ Icc (lowerLog x) (Chebyshev.theta x) ∧ u x ∈ uIcc x (ξ x) ∧
        x ^ 2 * Real.log x * integralSlope x (lowerLog x) =
          A x * (ξ x - x) + x ^ 2 * (Real.log (1 + 1 / x) - 1 / x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hLtop.eventually_gt_atTop 1] with x hx hL
    exact hw x hx hL
  have huRatio : Tendsto (fun x => u x / x) atTop (𝓝 1) := by
    have hmin : Tendsto (fun x : ℝ => min 1 (lowerLog x / x)) atTop (𝓝 1) := by
      simpa only [min_self] using (tendsto_const_nhds (x := (1 : ℝ))).min hLratio
    have hmax : Tendsto (fun x : ℝ => max 1 (Chebyshev.theta x / x)) atTop (𝓝 1) := by
      simpa only [max_self] using (tendsto_const_nhds (x := (1 : ℝ))).max htheta
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hlate] with x hx hwx
      have hleft := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (lowerLog x / x)) hx.le
      have hright := (le_div_iff₀ hx).mp (min_le_right (1 : ℝ) (lowerLog x / x))
      have huLower : min x (ξ x) ≤ u x := hwx.2.1.1
      exact (le_div_iff₀ hx).mpr
        ((le_min (by simpa only [one_mul] using hleft) (hright.trans hwx.1.1)).trans huLower)
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hlate] with x hx hwx
      have hleft := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (Chebyshev.theta x / x)) hx.le
      have hright := (div_le_iff₀ hx).mp (le_max_right (1 : ℝ) (Chebyshev.theta x / x))
      have huUpper : u x ≤ max x (ξ x) := hwx.2.1.2
      exact (div_le_iff₀ hx).mpr
        (huUpper.trans (max_le (by simpa only [one_mul] using hleft) (hwx.1.2.trans hright)))
  have hA : Tendsto A atTop (𝓝 1) := density_scale_tendsto huRatio
  have hNat : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨fun p => A (p : ℝ), hA.comp hNat, ?_⟩
  have hbound : ∀ᶠ x : ℝ in atTop, 0 < A x ∧ A x < 2 :=
    hA.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hNat.eventually hlate, hNat.eventually hbound,
    hNat.eventually (hLtop.eventually_gt_atTop 1),
    hNat.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with p hwx hAx hL hlog hp
  let x : ℝ := p
  change ξ x ∈ Icc (lowerLog x) (Chebyshev.theta x) ∧ u x ∈ uIcc x (ξ x) ∧
    x ^ 2 * Real.log x * integralSlope x (lowerLog x) =
      A x * (ξ x - x) + x ^ 2 * (Real.log (1 + 1 / x) - 1 / x) at hwx
  change 0 < A x ∧ A x < 2 at hAx
  change 1 < lowerLog x at hL
  change 1 ≤ Real.log x at hlog
  change 0 < A x ∧
    |x ^ 2 * Real.log x * slope p - A x * (Chebyshev.theta x - x)| ≤ 3 * Real.log x
  refine ⟨hAx.1, ?_⟩
  have hslope : slope p = integralSlope x (lowerLog x) := slope_eq_euler_sub_integral hp hL
  have hx : 0 < x := by
    change (0 : ℝ) < (p : ℝ)
    exact_mod_cast hp.pos
  have hshift : |ξ x - Chebyshev.theta x| ≤ Real.log x := by
    have hlo := hwx.1.1
    have hhi := hwx.1.2
    unfold lowerLog at hlo
    rw [abs_le]
    exact ⟨by linarith only [hlo], by linarith only [hhi, hlog]⟩
  let E := x ^ 2 * (Real.log (1 + 1 / x) - 1 / x)
  have hE : |E| ≤ 1 := euler_error hx
  rw [hslope, hwx.2.2]
  have hrewrite :
      A x * (ξ x - x) + E - A x * (Chebyshev.theta x - x) =
        E + A x * (ξ x - Chebyshev.theta x) := by ring
  change |A x * (ξ x - x) + E - A x * (Chebyshev.theta x - x)| ≤ 3 * Real.log x
  rw [hrewrite]
  calc
    _ ≤ |E| + |A x * (ξ x - Chebyshev.theta x)| := abs_add_le _ _
    _ ≤ 1 + 2 * Real.log x := by
      rw [abs_mul (A x), abs_of_pos hAx.1]
      exact add_le_add hE ((mul_le_mul_of_nonneg_left hshift hAx.1.le).trans
        (mul_le_mul_of_nonneg_right hAx.2.le (by linarith only [hlog])))
    _ ≤ _ := by linarith only [hlog]

/-- The j²-th prime, with the first prime indexed by one. -/
def squareIndexPrime (j : ℕ) : ℕ := Nat.nth Nat.Prime (j ^ 2 - 1)

theorem primeCounting_squareIndexPrime {j : ℕ} (hj : 0 < j) :
    Nat.primeCounting (squareIndexPrime j) = j ^ 2 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (j ^ 2 - 1) + 1) = j ^ 2
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  have hsq : 0 < j ^ 2 := by positivity
  omega

private theorem theta_sub_le_prime_count {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) ≤
      ((Nat.primeCounting b - Nat.primeCounting a : ℕ) : ℝ) * Real.log (b : ℝ) := by
  have hsub := Nat.primesLE_mono hab
  have hsum :
      (∑ p ∈ (Nat.primesLE b \ Nat.primesLE a), Real.log (p : ℝ)) +
        ∑ p ∈ Nat.primesLE a, Real.log (p : ℝ) =
          ∑ p ∈ Nat.primesLE b, Real.log (p : ℝ) := Finset.sum_sdiff hsub
  rw [Chebyshev.theta_eq_sum_primesLE_log b, Chebyshev.theta_eq_sum_primesLE_log a]
  calc
    _ = ∑ p ∈ (Nat.primesLE b \ Nat.primesLE a), Real.log (p : ℝ) := by
      linarith only [hsum]
    _ ≤ ∑ _p ∈ (Nat.primesLE b \ Nat.primesLE a), Real.log (b : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hmem := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
      exact Real.log_le_log (by exact_mod_cast hmem.2.pos) (by exact_mod_cast hmem.1)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
        Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

/-- At a positive excursion one may move to the preceding square-index prime.
The loss charges only the omitted prime logarithms. -/
theorem theta_signed_error_le_preceding_squareIndex {x : ℕ} (hx : 2 ≤ x) :
    let j := (Nat.primeCounting x).sqrt
    let p := squareIndexPrime j
    0 < j ∧ p ≤ x ∧
      Chebyshev.theta (x : ℝ) - x - (2 * (j : ℝ)) * Real.log (x : ℝ) ≤
        Chebyshev.theta (p : ℝ) - p := by
  dsimp only
  let k := Nat.primeCounting x
  let j := k.sqrt
  let p := squareIndexPrime j
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    have hxle := Nat.primeCounting_eq_zero_iff.mp h
    omega
  have hj : 0 < j := Nat.le_sqrt'.2 (by norm_num; omega : 1 ^ 2 ≤ k)
  have hlow : j ^ 2 ≤ k := Nat.sqrt_le' k
  have hp : p ≤ x := by
    apply Nat.lt_succ_iff.mp
    change Nat.nth Nat.Prime (j ^ 2 - 1) < x + 1
    apply Nat.nth_lt_of_lt_count
    change j ^ 2 - 1 < k
    have hj2 : 0 < j ^ 2 := by positivity
    omega
  have hdiff : Nat.primeCounting x - Nat.primeCounting p ≤ 2 * j := by
    rw [primeCounting_squareIndexPrime hj]
    change k - j ^ 2 ≤ 2 * j
    have h := Nat.sqrt_le_add k
    change k ≤ j * j + j + j at h
    rw [pow_two]
    omega
  have hθ := theta_sub_le_prime_count hp
  have hweight : ((Nat.primeCounting x - Nat.primeCounting p : ℕ) : ℝ) *
      Real.log (x : ℝ) ≤ (2 * (j : ℝ)) * Real.log (x : ℝ) := by
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast hdiff
    · exact Real.log_natCast_nonneg x
  refine ⟨hj, hp, ?_⟩
  have hp' : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hp
  linarith only [hθ, hweight, hp']

/-- At a negative excursion one may move to the following square-index
prime provided it has been reached by the count at twice the cutoff. -/
theorem theta_signed_error_le_following_squareIndex {x : ℕ}
    (hreach : ((Nat.primeCounting x).sqrt + 1) ^ 2 ≤ Nat.primeCounting (2 * x)) :
    let j := (Nat.primeCounting x).sqrt
    let p := squareIndexPrime (j + 1)
    x < p ∧ p ≤ 2 * x ∧
      (x : ℝ) - Chebyshev.theta (x : ℝ) -
          (2 * (j : ℝ) + 1) * Real.log ((2 * x : ℕ) : ℝ) ≤
        (p : ℝ) - Chebyshev.theta (p : ℝ) := by
  dsimp only
  let k := Nat.primeCounting x
  let j := k.sqrt
  let p := squareIndexPrime (j + 1)
  have hsmall : j ^ 2 ≤ k := Nat.sqrt_le' k
  have hlarge : k < (j + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have hp_gt : x < p := by
    change x + 1 ≤ Nat.nth Nat.Prime ((j + 1) ^ 2 - 1)
    apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).1
    change k ≤ (j + 1) ^ 2 - 1
    omega
  have hp_le : p ≤ 2 * x := by
    apply Nat.lt_succ_iff.mp
    change Nat.nth Nat.Prime ((j + 1) ^ 2 - 1) < 2 * x + 1
    apply Nat.nth_lt_of_lt_count
    change ((j + 1) ^ 2 - 1) < Nat.primeCounting (2 * x)
    change (j + 1) ^ 2 ≤ Nat.primeCounting (2 * x) at hreach
    omega
  have hdiff : Nat.primeCounting p - Nat.primeCounting x ≤ 2 * j + 1 := by
    change Nat.primeCounting (squareIndexPrime (j + 1)) - k ≤ 2 * j + 1
    rw [primeCounting_squareIndexPrime (by omega : 0 < j + 1)]
    have hs : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
    omega
  have hθ := theta_sub_le_prime_count hp_gt.le
  have hweight : ((Nat.primeCounting p - Nat.primeCounting x : ℕ) : ℝ) *
      Real.log (p : ℝ) ≤ (2 * (j : ℝ) + 1) * Real.log ((2 * x : ℕ) : ℝ) := by
    apply mul_le_mul
    · exact_mod_cast hdiff
    · exact Real.log_le_log (by exact_mod_cast (Nat.zero_lt_of_lt hp_gt)) (by exact_mod_cast hp_le)
    · exact Real.log_natCast_nonneg p
    · positivity
  refine ⟨hp_gt, hp_le, ?_⟩
  have hp' : (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
  linarith only [hθ, hweight, hp']

/-- Eventually the next square-index prime after a cutoff has already
appeared by twice the cutoff. The proof uses a dyadic theta increment. -/
theorem eventually_following_squareIndex_reached :
    ∀ᶠ x : ℕ in atTop,
      ((Nat.primeCounting x).sqrt + 1) ^ 2 ≤ Nat.primeCounting (2 * x) := by
  have htheta := EulerLayerRootCorrection.prime_number_limits.2
  have hband : ∀ᶠ y : ℝ in atTop,
      (7 / 8 : ℝ) < Chebyshev.theta y / y ∧
      Chebyshev.theta y / y < (9 / 8 : ℝ) :=
    ((tendsto_order.1 htheta).1 _ (by norm_num)).and
      ((tendsto_order.1 htheta).2 _ (by norm_num))
  have hlog : Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero
  have hlogBound : ∀ᶠ y : ℝ in atTop, Real.log y / Real.sqrt y < (1 / 40 : ℝ) :=
    (tendsto_order.1 hlog).2 _ (by norm_num)
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdouble : Tendsto (fun x : ℕ => ((2 * x : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 hcast
  filter_upwards [eventually_ge_atTop (1 : ℕ), hcast.eventually hband,
    hdouble.eventually hband, hdouble.eventually hlogBound] with x hx hxθ h2xθ h2log
  let j := (Nat.primeCounting x).sqrt
  let X : ℝ := x
  let Y : ℝ := (2 * x : ℕ)
  have hX : 1 ≤ X := by
    change (1 : ℝ) ≤ (x : ℝ)
    exact_mod_cast hx
  have hY : Y = 2 * X := by simp [X, Y]
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := by linarith
  have hθX : Chebyshev.theta X < (9 / 8 : ℝ) * X :=
    (div_lt_iff₀ hXpos).mp hxθ.2
  have hθY : (7 / 8 : ℝ) * Y < Chebyshev.theta Y :=
    (lt_div_iff₀ hYpos).mp h2xθ.1
  have hmass : X / 2 < Chebyshev.theta Y - Chebyshev.theta X := by
    linarith only [hθX, hθY, hY, hX]
  have hpi : Nat.primeCounting x ≤ x + 1 := Nat.count_le Nat.Prime
  have hj : j ^ 2 ≤ x + 1 := (Nat.sqrt_le' _).trans hpi
  have hjReal : (j : ℝ) ^ 2 ≤ X + 1 := by
    change (j : ℝ) ^ 2 ≤ (x : ℝ) + 1
    exact_mod_cast hj
  have hsX : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hXpos.le
  have hsY : (Real.sqrt Y) ^ 2 = Y := Real.sq_sqrt hYpos.le
  have hsLower : 1 ≤ Real.sqrt X := by
    simpa using Real.sqrt_le_sqrt hX
  have hjSqrt : (j : ℝ) ≤ 2 * Real.sqrt X := by
    by_contra! h
    have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt X)
      (Nat.cast_nonneg j)).2 h
    nlinarith only [hsq, hjReal, hsX, hX]
  have hYSqrt : Real.sqrt Y ≤ 2 * Real.sqrt X := by
    by_contra! h
    have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt X)
      (Real.sqrt_nonneg Y)).2 h
    nlinarith only [hsq, hY, hsX, hsY, hX]
  have hlogY : Real.log Y ≤ Real.sqrt X / 20 :=
    ((div_lt_iff₀ (Real.sqrt_pos.2 hYpos)).mp h2log).le.trans (by linarith only [hYSqrt])
  have hlogYnonneg : 0 ≤ Real.log Y := Real.log_nonneg (by linarith only [hY, hX])
  have hloss : (2 * (j : ℝ) + 1) * Real.log Y ≤ X / 4 := calc
    _ ≤ (5 * Real.sqrt X) * (Real.sqrt X / 20) :=
      mul_le_mul (by linarith only [hjSqrt, hsLower]) hlogY hlogYnonneg (by positivity)
    _ = _ := by nlinarith only [hsX]
  by_contra! hfail
  have hj2 : j ^ 2 ≤ Nat.primeCounting x := Nat.sqrt_le' _
  have hdiff : Nat.primeCounting (2 * x) - Nat.primeCounting x ≤ 2 * j + 1 := by
    have hexpand : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
    change Nat.primeCounting (2 * x) < (j + 1) ^ 2 at hfail
    omega
  have hdiffReal : ((Nat.primeCounting (2 * x) - Nat.primeCounting x : ℕ) : ℝ) ≤
      2 * (j : ℝ) + 1 := by exact_mod_cast hdiff
  have hNat : x ≤ 2 * x := by omega
  have hupper := (theta_sub_le_prime_count hNat).trans
    ((mul_le_mul_of_nonneg_right hdiffReal hlogYnonneg).trans hloss)
  linarith only [hmass, hupper, hX]

/-- The signed order of magnitude of the Chebyshev error at the sampled primes. -/
def SampledThetaBound (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    let p := (squareIndexPrime j : ℝ)
    η * (Chebyshev.theta p - p) ≤ C * (Real.sqrt p * Real.log p ^ 2)

/-- The corresponding criterion in terms of the literal primorial slope. -/
def SampledSlopeBound (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    let p := (squareIndexPrime j : ℝ)
    η * (p ^ 2 * Real.log p * slope (squareIndexPrime j)) ≤
      C * (Real.sqrt p * Real.log p ^ 2)

private theorem squareIndexPrime_tendsto : Tendsto squareIndexPrime atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (max n 1)] with j hj
  have h := Nat.add_two_le_nth_prime (j ^ 2 - 1)
  have hj1 : 1 ≤ j := (le_max_right n 1).trans hj
  have hj2 : j ≤ j ^ 2 := by nlinarith
  change j ^ 2 - 1 + 2 ≤ squareIndexPrime j at h
  omega

theorem sampledSlopeBound_iff_sampledThetaBound {η : ℝ}
    (hη : η = 1 ∨ η = -1) : SampledSlopeBound η ↔ SampledThetaBound η := by
  have hηabs : |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
  obtain ⟨A, hA, hAspec⟩ := slope_signed_asymptotic
  have hAlo : ∀ᶠ p : ℕ in atTop, (1 / 2 : ℝ) < A p :=
    (tendsto_order.1 hA).1 _ (by norm_num)
  have hAhi : ∀ᶠ p : ℕ in atTop, A p < 2 :=
    (tendsto_order.1 hA).2 _ (by norm_num)
  have hlog : ∀ᶠ p : ℕ in atTop, 1 ≤ Real.log (p : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hdata : ∀ᶠ j : ℕ in atTop,
      let p := (squareIndexPrime j : ℝ)
      let a := A (squareIndexPrime j)
      let E := η * (Chebyshev.theta p - p)
      let S := η * (p ^ 2 * Real.log p * slope (squareIndexPrime j))
      (1 / 2 : ℝ) < a ∧ a < 2 ∧
        0 ≤ Real.sqrt p * Real.log p ^ 2 ∧
        Real.log p ≤ Real.sqrt p * Real.log p ^ 2 ∧
        |S - a * E| ≤ 3 * Real.log p := by
    filter_upwards [squareIndexPrime_tendsto.eventually hAlo,
      squareIndexPrime_tendsto.eventually hAhi, squareIndexPrime_tendsto.eventually hAspec,
      squareIndexPrime_tendsto.eventually hlog] with j hlo hhi hspec hlogj
    dsimp only
    let p := (squareIndexPrime j : ℝ)
    have hp : (squareIndexPrime j).Prime := Nat.prime_nth_prime _
    have hp1 : 1 ≤ p := by
      change (1 : ℝ) ≤ (squareIndexPrime j : ℝ)
      exact_mod_cast hp.one_lt.le
    have hs : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp1
    have hlogj' : 1 ≤ Real.log p := hlogj
    have hscale : Real.log p ≤ Real.sqrt p * Real.log p ^ 2 := calc
      _ ≤ Real.log p ^ 2 := by nlinarith only [hlogj']
      _ = 1 * Real.log p ^ 2 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    have herr := (hspec hp).2
    refine ⟨hlo, hhi, by positivity, hscale, ?_⟩
    rw [show η * (p ^ 2 * Real.log p * slope (squareIndexPrime j)) -
      A (squareIndexPrime j) * (η * (Chebyshev.theta p - p)) =
      η * (p ^ 2 * Real.log p * slope (squareIndexPrime j) -
        A (squareIndexPrime j) * (Chebyshev.theta p - p)) by ring,
      abs_mul η, hηabs, one_mul]
    exact herr
  constructor
  · rintro ⟨C, hC, hS⟩
    refine ⟨2 * (C + 3), by positivity, ?_⟩
    filter_upwards [hS, hdata] with j hSj hd
    dsimp only at hSj hd ⊢
    let p := (squareIndexPrime j : ℝ)
    let a := A (squareIndexPrime j)
    let E := η * (Chebyshev.theta p - p)
    let S := η * (p ^ 2 * Real.log p * slope (squareIndexPrime j))
    let H := Real.sqrt p * Real.log p ^ 2
    obtain ⟨hal, _, hH, hlog, he⟩ := hd
    have he' := (abs_le.mp he).1
    have ha : 0 < a := by linarith only [hal]
    have hE : a * E ≤ (C + 3) * H := by
      change -(3 * Real.log p) ≤ S - a * E at he'
      change S ≤ C * H at hSj
      change Real.log p ≤ H at hlog
      linarith only [he', hSj, hlog]
    change E ≤ 2 * (C + 3) * H
    have hCh : 0 ≤ (C + 3) * H := mul_nonneg (by linarith) hH
    have hdouble : 0 ≤ 2 * (C + 3) * H := by linarith only [hCh]
    have hmul : (C + 3) * H ≤ a * (2 * (C + 3) * H) := calc
      _ = (1 / 2 : ℝ) * (2 * (C + 3) * H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hal.le hdouble
    apply (mul_le_mul_iff_left₀ ha).mp
    rw [mul_comm E a, mul_comm (2 * (C + 3) * H) a]
    exact hE.trans hmul
  · rintro ⟨C, hC, hE⟩
    refine ⟨2 * C + 3, by positivity, ?_⟩
    filter_upwards [hE, hdata] with j hEj hd
    dsimp only at hEj hd ⊢
    let p := (squareIndexPrime j : ℝ)
    let a := A (squareIndexPrime j)
    let E := η * (Chebyshev.theta p - p)
    let S := η * (p ^ 2 * Real.log p * slope (squareIndexPrime j))
    let H := Real.sqrt p * Real.log p ^ 2
    obtain ⟨hal, hah, hH, hlog, he⟩ := hd
    have he' := (abs_le.mp he).2
    have ha : 0 ≤ a := by linarith only [hal]
    change E ≤ C * H at hEj
    have hent := (mul_le_mul_of_nonneg_left hEj ha).trans
      (mul_le_mul_of_nonneg_right hah.le (mul_nonneg hC hH))
    change S - a * E ≤ 3 * Real.log p at he'
    change Real.log p ≤ H at hlog
    change S ≤ (2 * C + 3) * H
    linarith only [he', hent, hlog]

private def thetaScale (x : ℝ) : ℝ := Real.sqrt x * Real.log x ^ 2

private theorem thetaScale_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    thetaScale x ≤ thetaScale y := by
  unfold thetaScale
  exact mul_le_mul (Real.sqrt_le_sqrt hxy)
    (pow_le_pow_left₀ (Real.log_nonneg hx)
      (Real.log_le_log (zero_lt_one.trans_le hx) hxy) 2)
    (sq_nonneg _) (Real.sqrt_nonneg _)

private theorem thetaScale_double {x : ℝ} (hx : 2 ≤ x) :
    thetaScale (2 * x) ≤ 8 * thetaScale x := by
  have hx0 : 0 ≤ x := by linarith
  have hlog : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (show x ≠ 0 by linarith)]
    linarith only [Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hx]
  have hs : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_right
      (by simpa using (Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)))
      (Real.sqrt_nonneg x)
  unfold thetaScale
  calc
    _ ≤ (2 * Real.sqrt x) * (2 * Real.log x) ^ 2 :=
      mul_le_mul hs (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem primeCounting_sqrt_bound {x : ℕ} (hx : 1 ≤ x) :
    ((Nat.primeCounting x).sqrt : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
  have hj : (Nat.primeCounting x).sqrt ^ 2 ≤ x + 1 :=
    (Nat.sqrt_le' _).trans (Nat.count_le Nat.Prime)
  have hj' : ((Nat.primeCounting x).sqrt : ℝ) ^ 2 ≤ (x : ℝ) + 1 := by
    exact_mod_cast hj
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ x by positivity)
  by_contra! h
  have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt (x : ℝ))
    (Nat.cast_nonneg (Nat.primeCounting x).sqrt)).2 h
  nlinarith only [hsq, hj', hs, hx']

private theorem primeCounting_sqrt_tendsto :
    Tendsto (fun x : ℕ => (Nat.primeCounting x).sqrt) atTop atTop := by
  refine tendsto_atTop.2 fun b =>
    (Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (b ^ 2))).mono ?_
  intro x hx
  exact Nat.le_sqrt'.2 hx

/-- Square-index control implies the same signed pointwise order of magnitude
of the Chebyshev theta error at all sufficiently large natural arguments. -/
theorem sampledThetaBound_natural {η : ℝ} (hη : η = 1 ∨ η = -1)
    (h : SampledThetaBound η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
      η * (Chebyshev.theta (x : ℝ) - x) ≤ C * thetaScale (x : ℝ) := by
  obtain ⟨C, hC, hCbound⟩ := h
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hnext : Tendsto (fun x : ℕ => (Nat.primeCounting x).sqrt + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => (tendsto_atTop.1 primeCounting_sqrt_tendsto b).mono ?_
    intro x hb
    exact hb.trans (Nat.le_succ _)
  refine ⟨8 * C + 10, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog,
    primeCounting_sqrt_tendsto.eventually hCbound,
    hnext.eventually hCbound, eventually_following_squareIndex_reached]
    with x hx hlogX hprev hnext hreach
  let j := (Nat.primeCounting x).sqrt
  let X : ℝ := x
  have hX : 2 ≤ X := by
    change (2 : ℝ) ≤ (x : ℝ)
    exact_mod_cast hx
  have hlog : 1 ≤ Real.log X := hlogX
  have hj : (j : ℝ) ≤ 2 * Real.sqrt X := primeCounting_sqrt_bound (by omega)
  have hs : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt (show 1 ≤ X by linarith)
  have hlogs : Real.log X ≤ Real.log X ^ 2 := by nlinarith only [hlog]
  have hnonneg : 0 ≤ thetaScale X := by unfold thetaScale; positivity
  rcases hη with rfl | rfl
  · obtain ⟨_, hp, htransfer⟩ := theta_signed_error_le_preceding_squareIndex hx
    let p := squareIndexPrime j
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime (j ^ 2 - 1)).one_lt.le
    have hpX : (p : ℝ) ≤ X := by
      change (p : ℝ) ≤ (x : ℝ)
      exact_mod_cast hp
    have hscale := thetaScale_mono hp1 hpX
    have hsamp : Chebyshev.theta (p : ℝ) - p ≤ C * thetaScale (p : ℝ) := by
      simpa only [one_mul, thetaScale, p, j] using hprev
    have hterm := hsamp.trans (mul_le_mul_of_nonneg_left hscale hC)
    have hloss : (2 * (j : ℝ)) * Real.log X ≤ 4 * thetaScale X := calc
      _ ≤ (4 * Real.sqrt X) * Real.log X ^ 2 :=
        mul_le_mul (by linarith only [hj]) hlogs (by linarith) (by positivity)
      _ = _ := by unfold thetaScale; ring
    change 1 * (Chebyshev.theta X - X) ≤ (8 * C + 10) * thetaScale X
    change Chebyshev.theta X - X - (2 * (j : ℝ)) * Real.log X ≤
      Chebyshev.theta (p : ℝ) - p at htransfer
    nlinarith only [htransfer, hterm, hloss, mul_nonneg hC hnonneg, hnonneg]
  · obtain ⟨_, hp, htransfer⟩ := theta_signed_error_le_following_squareIndex hreach
    let p := squareIndexPrime (j + 1)
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_nth_prime ((j + 1) ^ 2 - 1)).one_lt.le
    have hpX : (p : ℝ) ≤ 2 * X := by
      change (p : ℝ) ≤ 2 * (x : ℝ)
      exact_mod_cast hp
    have hscale := (thetaScale_mono hp1 hpX).trans (thetaScale_double hX)
    have hsamp : (p : ℝ) - Chebyshev.theta (p : ℝ) ≤ C * thetaScale (p : ℝ) := by
      simpa only [neg_mul, one_mul, neg_sub, thetaScale, p, j] using hnext
    have hterm := hsamp.trans (mul_le_mul_of_nonneg_left hscale hC)
    have hlog2 : Real.log (2 * X) ≤ 2 * Real.log X ^ 2 := by
      rw [Real.log_mul (by norm_num) (show X ≠ 0 by linarith)]
      linarith only [hlogs, Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hX]
    have hloss : (2 * (j : ℝ) + 1) * Real.log (2 * X) ≤ 10 * thetaScale X := calc
      _ ≤ (5 * Real.sqrt X) * (2 * Real.log X ^ 2) :=
        mul_le_mul (by linarith only [hj, hs]) hlog2
          (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by unfold thetaScale; ring
    have hcast : ((2 * x : ℕ) : ℝ) = 2 * X := by simp [X]
    rw [hcast] at htransfer
    change X - Chebyshev.theta X -
      (2 * (j : ℝ) + 1) * Real.log (2 * X) ≤
      (p : ℝ) - Chebyshev.theta (p : ℝ) at htransfer
    change (-1) * (Chebyshev.theta X - X) ≤ (8 * C + 10) * thetaScale X
    linarith only [htransfer, hterm, hloss]

private theorem sampledThetaBound_realPsi {η : ℝ} (hη : η = 1 ∨ η = -1)
    (h : SampledThetaBound η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      η * (Chebyshev.psi x - x) ≤ C * thetaScale x := by
  obtain ⟨C, hC, hnat⟩ := sampledThetaBound_natural hη h
  obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hηabs : |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hfloor : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  refine ⟨C + |B| + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hfloor.eventually (eventually_ge_atTop (1 : ℕ)), hfloor.eventually hnat]
    with x hx hlog hn hbound
  let n := ⌊x⌋₊
  have hn1 : (1 : ℝ) ≤ n := by
    change (1 : ℝ) ≤ (⌊x⌋₊ : ℝ)
    exact_mod_cast hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hgap : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have htheta : Chebyshev.theta x = Chebyshev.theta (n : ℝ) :=
    Chebyshev.theta_eq_theta_coe_floor x
  have htail0 : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have htail : Chebyshev.psi x - Chebyshev.theta x ≤ |B| * Real.sqrt x :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg x))
  have hdiff : |(Chebyshev.psi x - x) - (Chebyshev.theta (n : ℝ) - n)| ≤
      |B| * Real.sqrt x + 1 := by
    rw [← htheta, show (Chebyshev.psi x - x) - (Chebyshev.theta x - (n : ℝ)) =
        (Chebyshev.psi x - Chebyshev.theta x) + ((n : ℝ) - x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg htail0, abs_of_nonpos (sub_nonpos.mpr hnx)]
    linarith only [htail, hgap]
  have hsign :
      η * (Chebyshev.psi x - x) - η * (Chebyshev.theta (n : ℝ) - n) ≤
        |B| * Real.sqrt x + 1 := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rwa [abs_mul, hηabs, one_mul]
  have hsamp := hbound.trans (mul_le_mul_of_nonneg_left (thetaScale_mono hn1 hnx) hC)
  have hS : Real.sqrt x ≤ thetaScale x := by
    unfold thetaScale
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1 ≤ Real.log x ^ 2 by nlinarith only [hlog])
        (Real.sqrt_nonneg x)
  have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hBbound := mul_le_mul_of_nonneg_left hS (abs_nonneg B)
  have h1bound := hs1.trans hS
  linarith only [hsign, hsamp, hBbound, h1bound]

private theorem thetaScale_lt_power {σ C : ℝ} (hσ : 1 / 2 < σ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * thetaScale x ≤ x ^ σ := by
  have hp := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (sub_pos.mpr hσ)).tendsto_div_nhds_zero
  have hlim : Tendsto (fun x : ℝ => thetaScale x / x ^ σ) atTop (𝓝 0) := by
    refine hp.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hpow : x ^ σ = Real.sqrt x * x ^ (σ - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      congr 1
      ring
    rw [Real.rpow_two, hpow, thetaScale]
    field_simp [(Real.sqrt_pos.2 hx0).ne',
      (Real.rpow_pos_of_pos hx0 _).ne']
  have hC1 : 0 < C + 1 := by linarith
  have hsmall : ∀ᶠ x : ℝ in atTop, thetaScale x / x ^ σ < 1 / (C + 1) :=
    (tendsto_order.1 hlim).2 _ (by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall] with x hx h
  have hx0 : 0 < x := by linarith
  have hxσ : 0 < x ^ σ := Real.rpow_pos_of_pos hx0 _
  have hm : (C + 1) * thetaScale x < x ^ σ := by
    have hb := (div_lt_iff₀ hxσ).mp h
    have hb' : thetaScale x < x ^ σ / (C + 1) :=
      hb.trans_eq (by simp [div_eq_mul_inv, mul_comm])
    rw [mul_comm]
    exact (lt_div_iff₀ hC1).mp hb'
  have hnonneg : 0 ≤ thetaScale x := by unfold thetaScale; positivity
  linarith only [hm, hnonneg]

private theorem sampledThetaBound_of_RH {η : ℝ} (hη : η = 1 ∨ η = -1)
    (hRH : RiemannHypothesis) : SampledThetaBound η := by
  obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hηabs : |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hcast : Tendsto (fun j : ℕ => (squareIndexPrime j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp squareIndexPrime_tendsto
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  refine ⟨7 / 8 + |B|, by positivity, ?_⟩
  filter_upwards [hcast.eventually (eventually_ge_atTop (5000 : ℝ)), hlog] with j hj hl
  dsimp only
  let p := (squareIndexPrime j : ℝ)
  have hlogp : 1 ≤ Real.log p := hl
  have hψ : |Chebyshev.psi p - p| ≤ (7 / 8 : ℝ) * thetaScale p := by
    simpa only [ConjectureMachines.Semantics.Riemann.SchoenfeldPsiBound,
      thetaScale, mul_assoc, p] using
      ConjectureMachines.Semantics.Riemann.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le hRH hj
  have ht0 : 0 ≤ Chebyshev.psi p - Chebyshev.theta p :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi p)
  have ht : Chebyshev.psi p - Chebyshev.theta p ≤ |B| * Real.sqrt p :=
    (hB p).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg p))
  have ht' : |Chebyshev.theta p - Chebyshev.psi p| ≤ |B| * thetaScale p := by
    rw [abs_sub_comm, abs_of_nonneg ht0]
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg B))
    unfold thetaScale
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1 ≤ Real.log p ^ 2 by nlinarith only [hlogp])
        (Real.sqrt_nonneg p)
  change η * (Chebyshev.theta p - p) ≤ (7 / 8 + |B|) * thetaScale p
  calc
    _ ≤ |η * (Chebyshev.theta p - p)| := le_abs_self _
    _ = |Chebyshev.theta p - p| := by rw [abs_mul, hηabs, one_mul]
    _ ≤ |Chebyshev.theta p - Chebyshev.psi p| + |Chebyshev.psi p - p| := by
      simpa only [sub_add_sub_cancel] using
        (abs_add_le (Chebyshev.theta p - Chebyshev.psi p) (Chebyshev.psi p - p))
    _ ≤ _ := by linarith only [ht', hψ]

/-- For either fixed sign, the square-index primorial slope criterion
is equivalent to Mathlib's Riemann hypothesis. -/
theorem riemannHypothesis_iff_sampledSlopeBound {η : ℝ} (hη : η = 1 ∨ η = -1) :
    RiemannHypothesis ↔ SampledSlopeBound η := by
  refine ⟨fun h => (sampledSlopeBound_iff_sampledThetaBound hη).2
    (sampledThetaBound_of_RH hη h), ?_⟩
  intro hh
  obtain ⟨C, hC, hpsi⟩ := sampledThetaBound_realPsi hη
    ((sampledSlopeBound_iff_sampledThetaBound hη).1 hh)
  apply D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction.golden_right_half_strip_implies_rh
  intro ρ hzero hρ hρlt
  let σ := (1 / 2 + ρ.re) / 2
  have hσ : 1 / 2 < σ := by dsimp [σ]; linarith only [hρ]
  have hσρ : σ < ρ.re := by dsimp [σ]; linarith only [hρ]
  have hglobal : ∀ᶠ x : ℝ in atTop, η * (Chebyshev.psi x - x) ≤ x ^ σ := by
    filter_upwards [hpsi, thetaScale_lt_power hσ hC] with x h1 h2
    exact h1.trans h2
  obtain ⟨X, hX⟩ := eventually_atTop.1 hglobal
  obtain ⟨hp, hm⟩ := PsiPowerExcursions.psi_two_sided_power_excursions_of_off_line_zero
      (by linarith : 0 < σ) hσρ hρlt hzero 1 one_pos X
  rcases hη with rfl | rfl
  · obtain ⟨u, hu, hv⟩ := hp
    have hb := hX u hu.le
    linarith only [hb, hv]
  · obtain ⟨v, hv, hw⟩ := hm
    have hb := hX v hv.le
    linarith only [hb, hw]

end

end D5.S3.Arith.Robin.PrimorialRobinSlope

#print axioms D5.S3.Arith.Robin.PrimorialRobinSlope.slope_eq_euler_sub_integral
#print axioms D5.S3.Arith.Robin.PrimorialRobinSlope.slope_signed_asymptotic
#print axioms D5.S3.Arith.Robin.PrimorialRobinSlope.theta_signed_error_le_preceding_squareIndex
#print axioms D5.S3.Arith.Robin.PrimorialRobinSlope.theta_signed_error_le_following_squareIndex
#print axioms D5.S3.Arith.Robin.PrimorialRobinSlope.eventually_following_squareIndex_reached
#print axioms D5.S3.Arith.Robin.PrimorialRobinSlope.sampledSlopeBound_iff_sampledThetaBound
#print axioms D5.S3.Arith.Robin.PrimorialRobinSlope.sampledThetaBound_natural
#print axioms D5.S3.Arith.Robin.PrimorialRobinSlope.riemannHypothesis_iff_sampledSlopeBound
