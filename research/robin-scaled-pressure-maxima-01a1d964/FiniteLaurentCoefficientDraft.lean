import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-!
# Isolated finite Laurent pole coefficients

For the finite-order extension of long-window pole exclusion in request #879,
comment 7274044460. The index n is the pole order minus one. The coefficient
a j multiplies the inverse power j+1. The comparison keeps the Cauchy error,
so the existing moment argument can use a derivative order beyond a fixed
threshold. The strict radius inequality also gives an eventual lower bound
on the actual normalized derivative alone.

Draft proof terms, pending elaboration against the pinned Mathlib.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Set Metric
open scoped Topology BigOperators

namespace FiniteLaurentCoefficientDraft

def principalPart (ρ : ℂ) (n : ℕ) (a : ℕ → ℂ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), a j / (x - ρ) ^ (j + 1)

def polePolynomialValue (n : ℕ) (a : ℕ → ℂ) (w : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (a j / w ^ (j + 1)) * ((k + j).choose j : ℂ)

def principalCoefficient (ρ : ℂ) (n : ℕ) (a : ℕ → ℂ) (z : ℂ) (k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k / (z - ρ) ^ k) * polePolynomialValue n a (z - ρ) k

private theorem analyticAt_laurent_term (ρ z c : ℂ) (j : ℕ) (hz : z ≠ ρ) :
    AnalyticAt ℂ (fun x : ℂ => c / (x - ρ) ^ (j + 1)) z :=
  analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow (j + 1))
    (pow_ne_zero _ (sub_ne_zero.mpr hz))

private theorem analyticAt_principalPart (ρ z : ℂ) (n : ℕ) (a : ℕ → ℂ)
    (hz : z ≠ ρ) : AnalyticAt ℂ (principalPart ρ n a) z := by
  unfold principalPart
  exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_laurent_term ρ z (a j) j hz

/-- The normalized derivative of one inverse power, using the integer-power
derivative and the rising factorial identity. -/
private theorem normalized_laurent_term (ρ z c : ℂ) (j k : ℕ) (hz : z ≠ ρ) :
    iteratedDeriv k (fun x : ℂ => c / (x - ρ) ^ (j + 1)) z / (k.factorial : ℂ) =
      ((-1 : ℂ) ^ k / (z - ρ) ^ k) *
        ((c / (z - ρ) ^ (j + 1)) * ((k + j).choose j : ℂ)) := by
  have hw : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfun : (fun x : ℂ => c / (x - ρ) ^ (j + 1)) =
      (fun x : ℂ => c * (x - ρ) ^ (-((j + 1 : ℕ) : ℤ))) := by
    funext x
    simp only [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hshift :
      iteratedDeriv k (fun x : ℂ => (x - ρ) ^ (-((j + 1 : ℕ) : ℤ))) z =
        iteratedDeriv k (fun x : ℂ => x ^ (-((j + 1 : ℕ) : ℤ))) (z - ρ) :=
    congrFun (iteratedDeriv_comp_sub_const k (fun x : ℂ => x ^ (-((j + 1 : ℕ) : ℤ))) ρ) z
  have hderiv :
      iteratedDeriv k (fun x : ℂ => (x - ρ) ^ (-((j + 1 : ℕ) : ℤ))) z =
        (∏ i ∈ Finset.range k, (((-((j + 1 : ℕ) : ℤ) : ℤ) : ℂ) - (i : ℂ))) *
          (z - ρ) ^ (-((j + 1 : ℕ) : ℤ) - (k : ℤ)) := by
    rw [hshift, iteratedDeriv_eq_iterate, iter_deriv_zpow]
  have hprod :
      (∏ i ∈ Finset.range k, (((-((j + 1 : ℕ) : ℤ) : ℤ) : ℂ) - (i : ℂ))) =
        (-1 : ℂ) ^ k * ((j + 1).ascFactorial k : ℂ) := by
    calc
      _ = ∏ i ∈ Finset.range k, -((j + 1 + i : ℕ) : ℂ) := by
        apply Finset.prod_congr rfl
        intro i hi
        push_cast
        ring
      _ = _ := by
        rw [Finset.prod_neg, Finset.card_range, Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  have hchoose : (j + k).choose k = (k + j).choose j := by
    calc
      (j + k).choose k = (k + j).choose k := by rw [Nat.add_comm j k]
      _ = _ := Nat.choose_symm_add
  have hpower :
      -((j + 1 : ℕ) : ℤ) - (k : ℤ) = -((j + 1 + k : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hfun, iteratedDeriv_const_mul_field, hderiv, hprod, hpower,
    zpow_neg, zpow_natCast, Nat.ascFactorial_eq_factorial_mul_choose,
    hchoose, Nat.cast_mul, pow_add]
  field_simp [hw, hf]

/-- Exact normalized derivative of the finite Laurent principal part. -/
theorem normalized_principal_part_deriv (ρ z : ℂ) (n k : ℕ) (a : ℕ → ℂ)
    (hz : z ≠ ρ) :
    iteratedDeriv k (principalPart ρ n a) z / (k.factorial : ℂ) =
      principalCoefficient ρ n a z k := by
  unfold principalPart principalCoefficient polePolynomialValue
  rw [iteratedDeriv_fun_sum, Finset.sum_div, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun j _ => normalized_laurent_term ρ z (a j) j k hz
  · intro j hj
    exact (analyticAt_laurent_term ρ z (a j) j hz).contDiffAt

/-- The sum of all lower-degree terms is eventually bounded by any fixed
positive fraction of the top binomial term. The adjacent-degree ratio is
n/(k+n), so no polynomial representation is needed. -/
private theorem eventually_binomial_tail_small (n : ℕ) (b : ℕ → ℂ)
    {scale : ℝ} (hscale : 0 < scale) :
    ∀ᶠ k : ℕ in atTop,
      ‖∑ j ∈ Finset.range n, b j * ((k + j).choose j : ℂ)‖ ≤
        (scale / 2) * ((k + n).choose n : ℝ) := by
  cases n with
  | zero =>
    exact Eventually.of_forall fun k => by simp <;> positivity
  | succ m =>
    let S : ℝ := ∑ j ∈ Finset.range (m + 1), ‖b j‖
    have ht : Tendsto
        (fun k : ℕ => S * ((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ))
        atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (S * ((m + 1 : ℕ) : ℝ))).comp
        (tendsto_add_atTop_nat (m + 1))
    filter_upwards [ht.eventually_lt_const (show 0 < scale / 2 by positivity)] with k hk
    have hmono (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
        (k + j).choose j ≤ (k + m).choose m := by
      rw [← @Nat.choose_symm_add k j, ← @Nat.choose_symm_add k m]
      exact Nat.choose_le_choose k (by have := Finset.mem_range.mp hj; omega)
    have hcrossNat :
        (k + (m + 1)) * (k + m).choose m =
          (k + (m + 1)).choose (m + 1) * (m + 1) := by
      simpa only [Nat.add_assoc] using Nat.add_one_mul_choose_eq (k + m) m
    have hcross :
        ((k + (m + 1) : ℕ) : ℝ) * ((k + m).choose m : ℝ) =
          ((k + (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcrossNat
    have hden : ((k + (m + 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have hratio :
        S * ((k + m).choose m : ℝ) =
          (S * ((m + 1 : ℕ) : ℝ) / ((k + (m + 1) : ℕ) : ℝ)) *
            ((k + (m + 1)).choose (m + 1) : ℝ) := by
      have hh : ((k + m).choose m : ℝ) =
          (((k + (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) /
            ((k + (m + 1) : ℕ) : ℝ) :=
        (eq_div_iff hden).2 (by simpa only [mul_comm] using hcross)
      rw [hh]
      ring
    change ‖∑ j ∈ Finset.range (m + 1), b j * ((k + j).choose j : ℂ)‖ ≤
      (scale / 2) * ((k + (m + 1)).choose (m + 1) : ℝ)
    calc
      _ ≤ ∑ j ∈ Finset.range (m + 1), ‖b j * ((k + j).choose j : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (m + 1), ‖b j‖ * ((k + m).choose m : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmono j hj) (norm_nonneg _)
      _ = S * ((k + m).choose m : ℝ) := by simp only [S, Finset.sum_mul]
      _ = _ := hratio
      _ ≤ _ := mul_le_mul_of_nonneg_right hk.le (by positivity)

private theorem choose_one_le (k n : ℕ) : 1 ≤ ((k + n).choose n : ℝ) := by
  exact_mod_cast (Nat.succ_le_of_lt (Nat.choose_pos (by omega : n ≤ k + n)))

/-- The highest inverse-power coefficient is nonzero, so the finite Laurent
polynomial has a positive eventual lower bound in modulus. -/
theorem eventually_polePolynomialValue_norm_lower (n : ℕ) (a : ℕ → ℂ) (w : ℂ)
    (hw : w ≠ 0) (ha : a n ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c ≤ ‖polePolynomialValue n a w k‖ := by
  let b : ℕ → ℂ := fun j => a j / w ^ (j + 1)
  have hb : 0 < ‖b n‖ := norm_pos_iff.mpr (div_ne_zero ha (pow_ne_zero _ hw))
  refine ⟨‖b n‖ / 2, by positivity, ?_⟩
  filter_upwards [eventually_binomial_tail_small n b hb] with k htail
  let T : ℂ := ∑ j ∈ Finset.range n, b j * ((k + j).choose j : ℂ)
  have hsplit : polePolynomialValue n a w k = T + b n * ((k + n).choose n : ℂ) := by
    simp only [polePolynomialValue, T, b, Finset.sum_range_succ]
  have hsub : b n * ((k + n).choose n : ℂ) - polePolynomialValue n a w k = -T := by
    rw [hsplit]
    ring
  have hr := norm_sub_norm_le (b n * ((k + n).choose n : ℂ)) (polePolynomialValue n a w k)
  rw [hsub, norm_neg, norm_mul, Complex.norm_natCast] at hr
  change ‖T‖ ≤ (‖b n‖ / 2) * ((k + n).choose n : ℝ) at htail
  have hlarge := le_mul_of_one_le_right (show 0 ≤ ‖b n‖ / 2 by positivity) (choose_one_le k n)
  nlinarith only [hr, htail, hlarge]

/-- Subtract the full principal part and fill only the value at the pole.
The local Laurent germ suffices for analyticity of the filled remainder. -/
private theorem isolated_finite_pole_remainder
    {F : ℂ → ℂ} {U : Set ℂ} {ρ : ℂ} {n : ℕ} {a : ℕ → ℂ}
    (hF : ∀ x ∈ U, x ≠ ρ → AnalyticAt ℂ F x)
    (hpart : ∃ H : ℂ → ℂ, AnalyticAt ℂ H ρ ∧
      F =ᶠ[𝓝[≠] ρ] (fun x => principalPart ρ n a x + H x)) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R U ∧
      ∀ x : ℂ, x ≠ ρ → F x = principalPart ρ n a x + R x := by
  classical
  obtain ⟨H, hH, hEq⟩ := hpart
  let R : ℂ → ℂ := Function.update (fun x => F x - principalPart ρ n a x) ρ (H ρ)
  refine ⟨R, ?_, ?_⟩
  · intro x hxU
    by_cases hx : x = ρ
    · subst x
      have hsame : R =ᶠ[𝓝 ρ] H := by
        filter_upwards [eventually_nhdsWithin_iff.mp hEq] with y hy
        by_cases hyρ : y = ρ
        · subst y
          simp [R]
        · simp only [R, Function.update_of_ne hyρ]
          rw [hy hyρ]
          ring
      exact hH.congr hsame.symm
    · have hsame : (fun y => F y - principalPart ρ n a y) =ᶠ[𝓝 x] R := by
        filter_upwards [eventually_ne_nhds hx] with y hy
        simp only [R, Function.update_of_ne hy]
      exact ((hF x hxU hx).sub (analyticAt_principalPart ρ x n a hx)).congr hsame
  · intro x hx
    simp only [R, Function.update_of_ne hx]
    ring

/-- Geometric bound for the error in every normalized Taylor coefficient.
Analyticity on a neighborhood of the closed disk is supplied by hF and the
punctured Laurent identity. No regularity of F at the pole is required. -/
theorem isolated_finite_pole_derivative_error
    {F : ℂ → ℂ} {U : Set ℂ} {ρ z : ℂ} {n : ℕ} {a : ℕ → ℂ}
    (hF : ∀ x ∈ U, x ≠ ρ → AnalyticAt ℂ F x)
    (hpart : ∃ H : ℂ → ℂ, AnalyticAt ℂ H ρ ∧
      F =ᶠ[𝓝[≠] ρ] (fun x => principalPart ρ n a x + H x))
    (hz : z ≠ ρ) {e : ℝ} (he : 0 < e) (hU : closedBall z e ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ,
      ‖iteratedDeriv k F z / (k.factorial : ℂ) -
        principalCoefficient ρ n a z k‖ ≤ B / e ^ k := by
  obtain ⟨R, hR, hEq⟩ := isolated_finite_pole_remainder hF hpart
  have hcont : ContinuousOn R (sphere z e) :=
    hR.continuousOn.mono (sphere_subset_closedBall.trans hU)
  obtain ⟨M, hM⟩ := (isCompact_sphere z e).exists_bound_of_continuousOn hcont
  let B : ℝ := max M 0
  have hsame : F =ᶠ[𝓝 z] (fun x => principalPart ρ n a x + R x) := by
    filter_upwards [eventually_ne_nhds hz] with x hx
    exact hEq x hx
  have hPz : AnalyticAt ℂ (principalPart ρ n a) z := analyticAt_principalPart ρ z n a hz
  have hRz : AnalyticAt ℂ R z := hR z (hU (mem_closedBall_self he.le))
  refine ⟨B, le_max_right _ _, ?_⟩
  intro k
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (C := B) k he (hR.differentiableOn.diffContOnCl_ball hU)
    (fun x hx => (hM x hx).trans (le_max_left M 0))
  have hnorm : ‖iteratedDeriv k R z‖ / (k.factorial : ℝ) ≤ B / e ^ k := by
    apply (div_le_iff₀ (show 0 < (k.factorial : ℝ) by positivity)).mpr
    convert hb using 1
    ring
  have herror : iteratedDeriv k F z / (k.factorial : ℂ) -
      principalCoefficient ρ n a z k = iteratedDeriv k R z / (k.factorial : ℂ) := by
    rw [hsame.iteratedDeriv_eq k, iteratedDeriv_fun_add hPz.contDiffAt hRz.contDiffAt,
      add_div, normalized_principal_part_deriv ρ z n k a hz]
    ring
  rw [herror, norm_div, Complex.norm_natCast]
  exact hnorm

/-- Comparison-ready complex-center estimate for the long-window moment
argument. The constants and threshold are independent of the derivative
order. -/
theorem eventually_isolated_finite_pole_coefficient_lower
    {F : ℂ → ℂ} {U : Set ℂ} {ρ z : ℂ} {n : ℕ} {a : ℕ → ℂ}
    (hF : ∀ x ∈ U, x ≠ ρ → AnalyticAt ℂ F x)
    (hpart : ∃ H : ℂ → ℂ, AnalyticAt ℂ H ρ ∧
      F =ᶠ[𝓝[≠] ρ] (fun x => principalPart ρ n a x + H x))
    (hz : z ≠ ρ) (ha : a n ≠ 0)
    {e : ℝ} (he : 0 < e) (hU : closedBall z e ⊆ U) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c / ‖z - ρ‖ ^ k ≤
        ‖iteratedDeriv k F z / (k.factorial : ℂ)‖ + B / e ^ k := by
  obtain ⟨B, hB, herr⟩ := isolated_finite_pole_derivative_error hF hpart hz he hU
  obtain ⟨c, hc, hlower⟩ :=
    eventually_polePolynomialValue_norm_lower n a (z - ρ) (sub_ne_zero.mpr hz) ha
  refine ⟨B, c, hB, hc, ?_⟩
  filter_upwards [hlower] with k hk
  have hnorm : ‖principalCoefficient ρ n a z k‖ =
      ‖polePolynomialValue n a (z - ρ) k‖ / ‖z - ρ‖ ^ k := by
    simp only [principalCoefficient, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow]
    ring
  have hmain := div_le_div_of_nonneg_right hk (pow_nonneg (norm_nonneg (z - ρ)) k)
  rw [← hnorm] at hmain
  have htriangle := norm_sub_norm_le (principalCoefficient ρ n a z k)
    (iteratedDeriv k F z / (k.factorial : ℂ))
  rw [norm_sub_rev] at htriangle
  linarith [herr k]

/-- With a strictly larger Cauchy radius the error is absorbed into half the
comparison constant, giving a lower bound on the actual coefficient. -/
theorem eventually_isolated_finite_pole_coefficient_norm_lower
    {F : ℂ → ℂ} {U : Set ℂ} {ρ z : ℂ} {n : ℕ} {a : ℕ → ℂ}
    (hF : ∀ x ∈ U, x ≠ ρ → AnalyticAt ℂ F x)
    (hpart : ∃ H : ℂ → ℂ, AnalyticAt ℂ H ρ ∧
      F =ᶠ[𝓝[≠] ρ] (fun x => principalPart ρ n a x + H x))
    (hz : z ≠ ρ) (ha : a n ≠ 0)
    {e : ℝ} (hde : ‖z - ρ‖ < e) (hU : closedBall z e ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c / ‖z - ρ‖ ^ k ≤ ‖iteratedDeriv k F z / (k.factorial : ℂ)‖ := by
  let d : ℝ := ‖z - ρ‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have he : 0 < e := hd.trans hde
  obtain ⟨B, c, hB, hc, hlower⟩ :=
    eventually_isolated_finite_pole_coefficient_lower hF hpart hz ha he hU
  have ht : Tendsto (fun k : ℕ => B * (d / e) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hd.le he.le)
        ((div_lt_one he).mpr hde)).const_mul B
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hlower, ht.eventually_lt_const (show 0 < c / 2 by positivity)] with k hk hsmall
  change c / d ^ k ≤ _ at hk
  change c / 2 / d ^ k ≤ _
  have herror : B / e ^ k ≤ (c / 2) / d ^ k := by
    apply (le_div_iff₀ (pow_pos hd k)).mpr
    calc
      B / e ^ k * d ^ k = B * (d / e) ^ k := by rw [div_pow]; ring
      _ ≤ c / 2 := hsmall.le
  have hhalf : c / d ^ k = (c / 2) / d ^ k + (c / 2) / d ^ k := by ring
  linarith only [hk, herror, hhalf]

/-- Direct specialization to the isolated disk supplied by the existing
vertical nearest-pole geometry. The local Laurent data come from the actual
continuation at the selected pole. -/
theorem eventually_finite_pole_lower_of_isolated_ball
    {F : ℂ → ℂ} {Z : Set ℂ} {n : ℂ → ℕ} {a : ℂ → ℕ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.re → z ∉ Z → AnalyticAt ℂ F z)
    (hpole : ∀ ρ ∈ Z, ∃ H : ℂ → ℂ, AnalyticAt ℂ H ρ ∧
      F =ᶠ[𝓝[≠] ρ] (fun x => principalPart ρ (n ρ) (a ρ) x + H x))
    (hlead : ∀ ρ ∈ Z, a ρ (n ρ) ≠ 0)
    {z ρ : ℂ} {R e : ℝ} (hρ : ρ ∈ Z) (hz : z ≠ ρ)
    (hR : R < z.re) (hisolate : ∀ w ∈ Z, w ∈ ball z R → w = ρ)
    (he : 0 < e) (heR : e < R) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c / ‖z - ρ‖ ^ k ≤
        ‖iteratedDeriv k F z / (k.factorial : ℂ)‖ + B / e ^ k := by
  refine eventually_isolated_finite_pole_coefficient_lower (U := ball z R)
    (n := n ρ) (a := a ρ) ?_ (hpole ρ hρ) hz (hlead ρ hρ) he ?_
  · intro w hw hwρ
    have hnorm : ‖w - z‖ < R := by simpa only [dist_eq_norm] using mem_ball.mp hw
    have hre := (abs_le.mp (Complex.abs_re_le_norm (w - z))).1
    simp only [Complex.sub_re] at hre
    exact hF w (by linarith) (fun hwZ => hwρ (hisolate w hwZ hw))
  · exact fun w hw => mem_ball.mpr ((mem_closedBall.mp hw).trans_lt heR)

end FiniteLaurentCoefficientDraft
