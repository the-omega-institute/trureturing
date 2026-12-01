/- GID: D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Threshold
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Games/HetyeiFlatBernoulli/Threshold
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The flat Bernoulli count inequality holds from rank twelve and reverses at eleven. -/

import D5.S3.Combinatorics.Games.HetyeiFlatBernoulli.Game
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The counting recurrence identifies the normalized differences with moments of an
integral operator. A negative eigenvalue and nonnegativity on its orthogonal
complement control the signs after the two finite seed coefficients. -/

open Finset Set
open scoped Interval

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Hetyei

noncomputable section

private def gameSeries (n : ℕ) : ℝ := (kappa (n + 1) : ℝ) / (n + 1).factorial

private def logSeries (n : ℕ) : ℝ := if n = 0 then 1 else 1 / n

private def gameCoeff : ℕ → ℝ
  | 0 => gameSeries 0
  | n + 1 => gameSeries (n + 1) - gameSeries n

private theorem normalized_term {n j : ℕ} (hj : j < n) :
    (((n - (j + 1)).factorial * (n + 1).choose (n - j) : ℕ) : ℝ) /
      (n + 1).factorial = 1 / ((n - j : ℕ) : ℝ) / (j + 1).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := n + 1) (k := n - j) (by omega)
  rw [show n + 1 - (n - j) = j + 1 by omega,
    show n - j = (n - (j + 1)) + 1 by omega, Nat.factorial_succ] at h
  have hr := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast at hr ⊢
  have hn : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-j by omega)
  have hsub : (n - (j + 1) : ℕ) + 1 = n - j := by omega
  have hcast : ((n - (j + 1) : ℕ) : ℝ) + 1 = ((n - j : ℕ) : ℝ) := by exact_mod_cast hsub
  rw [hcast] at hr
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
  calc
    _ = ((n + 1).choose ((n - (j + 1)) + 1) : ℝ) *
      (((n - j : ℕ) : ℝ) * (n - (j + 1)).factorial) * (j + 1).factorial := by
        rw [hsub]
        ring
    _ = _ := by simpa using hr

private theorem normalized_recurrence (n : ℕ) :
    (∑ j ∈ range (n + 1), gameSeries j * logSeries (n - j)) = 1 := by
  have h := congrArg (fun x : ℕ => (x : ℝ)) (kappa_recurrence n)
  push_cast at h
  rw [sum_range_succ, Nat.sub_self]
  simp only [logSeries, ite_true, mul_one]
  have hp : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ j : Fin n, gameSeries j * (if n - j.val = 0 then 1 else
        1 / ((n - j.val : ℕ) : ℝ))) + gameSeries n := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j => gameSeries j * (if n - j = 0 then 1 else 1 / ((n - j : ℕ) : ℝ)))]
    _ = ((∑ j : Fin n, (kappa (j.val + 1) : ℝ) *
      ((n - (j.val + 1)).factorial * (n + 1).choose (n - j.val))) +
      kappa (n + 1)) / (n + 1).factorial := by
      rw [add_div, sum_div]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [ite_eq_right (by have := j.isLt; omega)]
      unfold gameSeries
      rw [mul_div_assoc, show
        ((n - (j.val + 1)).factorial : ℝ) * ((n + 1).choose (n - j.val) : ℝ) =
          (((n - (j.val + 1)).factorial * (n + 1).choose (n - j.val) : ℕ) : ℝ) by push_cast; rfl,
        normalized_term j.isLt]
      ring
    _ = 1 := by rw [add_comm, ← h, div_self hp]

private def computeCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else n.factorial -
    ∑ j : Fin (n - 1), computeCount (j.val + 1) *
      ((n - 1 - (j.val + 1)).factorial * n.choose (n - 1 - j.val))
termination_by n
decreasing_by have := j.isLt; omega

private theorem kappa_eq_computeCount (n : ℕ) : kappa (n + 1) = computeCount (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [computeCount.eq_def]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [kappa_recurrence]
    have hs : (∑ j : Fin n, computeCount (j.val + 1) *
        ((n - (j.val + 1)).factorial * (n + 1).choose (n - j.val))) =
        ∑ j : Fin n, kappa (j.val + 1) *
        ((n - (j.val + 1)).factorial * (n + 1).choose (n - j.val)) := by
      apply sum_congr rfl
      intro j _
      rw [ih j j.isLt]
    trans kappa (n + 1) + (∑ j : Fin n, kappa (j.val + 1) *
        ((n - (j.val + 1)).factorial * (n + 1).choose (n - j.val))) -
        (∑ j : Fin n, kappa (j.val + 1) *
        ((n - (j.val + 1)).factorial * (n + 1).choose (n - j.val)))
    · rw [Nat.add_sub_cancel]
    · exact congrArg (fun v => (kappa (n + 1) + (∑ j : Fin n, kappa (j.val + 1) *
        ((n - (j.val + 1)).factorial * (n + 1).choose (n - j.val)))) - v) hs.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction evaluates the finite counting recurrence through rank thirteen.
private theorem exact_counts :
    computeCount 10 = 813840 ∧ computeCount 11 = 9057312 ∧
    computeCount 12 = 104856192 ∧ computeCount 13 = 1356379440 := by decide +kernel

private theorem exact_coefficients :
    gameCoeff 10 = (9552 : ℝ) / (10 : ℕ).factorial ∧
    gameCoeff 12 = -(519312 : ℝ) / (12 : ℕ).factorial := by
  have ⟨h10, h11, h12, h13⟩ := exact_counts
  change gameSeries 10 - gameSeries 9 = _ ∧ gameSeries 12 - gameSeries 11 = _
  unfold gameSeries
  norm_num only [kappa_eq_computeCount, h10, h11, h12, h13, Nat.reduceAdd]
  norm_num [Nat.factorial]

private abbrev Functions := C(ℝ, ℝ)

private def coordinate : Functions := ContinuousMap.id ℝ

private def integrate : Functions →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (0 : ℝ)..1, f x
  map_add' f g := intervalIntegral.integral_add
    (f.continuous.intervalIntegrable 0 1) (g.continuous.intervalIntegrable 0 1)
  map_smul' c f := intervalIntegral.integral_const_mul c f

private theorem integrate_apply (f : Functions) :
    integrate f = ∫ x in (0 : ℝ)..1, f x := rfl

private theorem integrate_coordinate_pow (n : ℕ) :
    integrate (coordinate ^ n) = 1 / (n + 1 : ℝ) := by
  change (∫ x in (0 : ℝ)..1, x ^ n) = _
  simp [integral_pow]

private def pairing (f g : Functions) : ℝ := integrate (f * g)

private theorem pairing_comm (f g : Functions) : pairing f g = pairing g f := by
  unfold pairing
  rw [mul_comm]

private theorem pairing_sub_left (f g h : Functions) :
    pairing (f - g) h = pairing f h - pairing g h := by
  simp [pairing, sub_mul]

private theorem pairing_sub_right (f g h : Functions) :
    pairing f (g - h) = pairing f g - pairing f h := by
  simp [pairing, mul_sub]

private theorem pairing_smul_left (c : ℝ) (f g : Functions) :
    pairing (c • f) g = c * pairing f g := by
  simp [pairing]

private theorem pairing_smul_right (c : ℝ) (f g : Functions) :
    pairing f (c • g) = c * pairing f g := by
  simp [pairing]

private theorem pairing_self_nonneg (f : Functions) : 0 ≤ pairing f f := by
  apply intervalIntegral.integral_nonneg_of_forall (by norm_num)
  intro x
  change 0 ≤ f x * f x
  exact mul_self_nonneg _

private theorem pairing_one (f : Functions) : pairing f 1 = integrate f := by
  simp [pairing]

private theorem pairing_coordinate_nonneg (f : Functions) :
    0 ≤ pairing (coordinate * f) f := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  change 0 ≤ x * f x * f x
  rw [mul_assoc]
  exact mul_nonneg hx.1 (mul_self_nonneg _)

-- Multiplication by the coordinate with a rank-one subtraction.
private def renewalOperator : Module.End ℝ Functions where
  toFun f := coordinate * f - integrate f • (1 : Functions)
  map_add' f g := by
    simp only [mul_add, map_add, add_smul]
    abel
  map_smul' c f := by
    simp [smul_sub, smul_smul]

private theorem renewalOperator_apply (f : Functions) :
    renewalOperator f = coordinate * f - integrate f • (1 : Functions) := rfl

private theorem renewal_symmetric (f g : Functions) :
    pairing (renewalOperator f) g = pairing f (renewalOperator g) := by
  rw [renewalOperator_apply, renewalOperator_apply, pairing_sub_left, pairing_sub_right,
    pairing_smul_left, pairing_smul_right, pairing_comm 1 g, pairing_one, pairing_one]
  simp only [pairing, mul_left_comm, mul_comm]

/-- Scale for the negative eigenvalue of the renewal operator. -/
private def poleScale : ℝ := Real.exp 1 - 1

private theorem poleScale_pos : 0 < poleScale := by
  unfold poleScale
  exact sub_pos.mpr (by simp)

private def poleFunction : Functions where
  toFun x := (1 + poleScale * max x 0)⁻¹
  continuous_toFun := by
    apply Continuous.inv₀ (by fun_prop)
    intro x
    have := mul_nonneg poleScale_pos.le (le_max_right x 0)
    linarith

private theorem poleFunction_apply {x : ℝ} (hx : 0 ≤ x) :
    poleFunction x = (1 + poleScale * x)⁻¹ := by
  change (1 + poleScale * max x 0)⁻¹ = _
  rw [max_eq_left hx]

private theorem poleFunction_integral : integrate poleFunction = poleScale⁻¹ := by
  rw [integrate_apply]
  have hid : (∫ x in (0 : ℝ)..1, poleFunction x) =
      ∫ x in (0 : ℝ)..1, (poleScale * x + 1)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rw [poleFunction_apply hx.1, add_comm]
  rw [hid]
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => (x + 1)⁻¹)
    poleScale_pos.ne']
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹)]
  simp only [mul_zero, zero_add, mul_one]
  rw [integral_inv_of_pos zero_lt_one (by linarith [poleScale_pos])]
  simp [poleScale, add_comm]

-- A globally continuous eigenfunction suffices on [0,1]. The cutoff in its
-- definition is solely to extend it to the whole real line.
private theorem poleFunction_local_eigen {x : ℝ} (hx : 0 ≤ x) :
    renewalOperator poleFunction x = -poleScale⁻¹ * poleFunction x := by
  rw [renewalOperator_apply, poleFunction_integral]
  change x * poleFunction x - poleScale⁻¹ * 1 = -poleScale⁻¹ * poleFunction x
  rw [poleFunction_apply hx]
  have hdenom : 0 < 1 + poleScale * x := by
    linarith [mul_nonneg poleScale_pos.le hx]
  rw [mul_one, ← div_eq_mul_inv, ← div_eq_mul_inv]
  calc
    _ = (x - poleScale⁻¹ * (1 + poleScale * x)) / (1 + poleScale * x) := by
      rw [sub_div, mul_div_cancel_right₀ _ hdenom.ne']
    _ = _ := by
      congr 1
      calc
        x - poleScale⁻¹ * (1 + poleScale * x) =
            x - (poleScale⁻¹ + (poleScale⁻¹ * poleScale) * x) := by ring
        _ = -poleScale⁻¹ := by rw [inv_mul_cancel₀ poleScale_pos.ne']; ring

private theorem pairing_pole (f : Functions) :
    pairing (renewalOperator f) poleFunction = -poleScale⁻¹ * pairing f poleFunction := by
  rw [renewal_symmetric, ← pairing_smul_right]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  change f x * renewalOperator poleFunction x = f x * (-poleScale⁻¹ * poleFunction x)
  rw [poleFunction_local_eigen hx.1]

-- Subtract a multiple of the pole function to produce a zero-integral vector.
-- Orthogonality makes the cross term vanish and the pole term is nonpositive.
private theorem renewal_nonneg_of_orthogonal (f : Functions) (hf : pairing f poleFunction = 0) :
    0 ≤ pairing (renewalOperator f) f := by
  let c := poleScale * integrate f
  let g := f - c • poleFunction
  have hg : integrate g = 0 := by
    simp [g, c, poleFunction_integral, mul_right_comm, poleScale_pos.ne']
  have hnonneg : 0 ≤ pairing (renewalOperator g) g := by
    rw [renewalOperator_apply, hg, zero_smul, sub_zero]
    exact pairing_coordinate_nonneg g
  have hcross : pairing (renewalOperator f) poleFunction = 0 := by
    rw [pairing_pole, hf, mul_zero]
  have heigen : pairing (renewalOperator poleFunction) poleFunction ≤ 0 := by
    rw [pairing_pole]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr poleScale_pos.le))
      (pairing_self_nonneg _)
  have hle : c * (c * pairing (renewalOperator poleFunction) poleFunction) ≤ 0 := by
    rw [← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) heigen
  simp only [g, map_sub, map_smul, pairing_sub_left, pairing_sub_right,
    pairing_smul_left, pairing_smul_right] at hnonneg
  rw [renewal_symmetric poleFunction f, pairing_comm poleFunction (renewalOperator f),
    hcross] at hnonneg
  linarith

-- Taking first differences in the game's normalized recurrence gives the
-- inverse convolution for the actual game coefficients.
private theorem gameCoeff_recurrence (n : ℕ) :
    gameCoeff (n + 1) = -(∑ j ∈ range (n + 1), gameCoeff j / ((n + 1 - j : ℕ) : ℝ)) := by
  have h : (∑ j ∈ range (n + 2), gameCoeff j * logSeries (n + 1 - j)) = 0 := by
    rw [sum_range_succ']
    simp only [gameCoeff, Nat.add_sub_add_right, Nat.sub_zero, sub_mul, sum_sub_distrib]
    have h₁ := normalized_recurrence (n + 1)
    rw [sum_range_succ'] at h₁
    simp only [Nat.add_sub_add_right, Nat.sub_zero] at h₁
    linarith [normalized_recurrence n]
  rw [sum_range_succ, Nat.sub_self] at h
  simp only [logSeries, ite_true, mul_one] at h
  have hsum : (∑ j ∈ range (n + 1),
      gameCoeff j * (if n + 1 - j = 0 then 1 else 1 / ((n + 1 - j : ℕ) : ℝ))) =
      ∑ j ∈ range (n + 1), gameCoeff j / ((n + 1 - j : ℕ) : ℝ) := by
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_right (show n + 1 - j ≠ 0 by have := mem_range.mp hj; omega)]
    ring
  rw [hsum] at h
  linarith

private def renewalMoment (n : ℕ) : ℝ := integrate ((renewalOperator ^ n) 1)

private theorem renewal_power_expand (n : ℕ) :
    (renewalOperator ^ n) 1 = coordinate ^ n -
      ∑ j ∈ range n, renewalMoment j • coordinate ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' renewalOperator n, Module.End.mul_apply, renewalOperator_apply]
    change coordinate * (renewalOperator ^ n) 1 - renewalMoment n • (1 : Functions) = _
    conv_lhs => rw [ih]
    rw [mul_sub, mul_sum, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      pow_succ' coordinate n, sub_add_eq_sub_sub]
    congr 2
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [mul_smul_comm, ← pow_succ', show n - 1 - j + 1 = n - j by omega]

private theorem integrate_renewal_power (n : ℕ) :
    renewalMoment n = 1 / (n + 1 : ℝ) -
      ∑ j ∈ range n, renewalMoment j / ((n + 1 - (j + 1) : ℕ) : ℝ) := by
  rw [renewalMoment, renewal_power_expand, map_sub, map_sum, integrate_coordinate_pow]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [map_smul, integrate_coordinate_pow, show n + 1 - (j + 1) = (n - 1 - j) + 1 by omega,
    Nat.cast_add, Nat.cast_one]
  simp [div_eq_mul_inv]

private theorem gameCoeff_eq_neg_renewalMoment (n : ℕ) :
    gameCoeff (n + 1) = -renewalMoment n := by
  have hzero : gameCoeff 0 = 1 := by simpa [gameCoeff, logSeries] using (normalized_recurrence 0)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [gameCoeff_recurrence, integrate_renewal_power, sum_range_succ', hzero, Nat.sub_zero,
      Nat.cast_add, Nat.cast_one]
    have hs : (∑ j ∈ range n, gameCoeff (j + 1) / ((n + 1 - (j + 1) : ℕ) : ℝ)) =
        -(∑ j ∈ range n, renewalMoment j / ((n + 1 - (j + 1) : ℕ) : ℝ)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      rw [ih j (mem_range.mp hj), neg_div]
    rw [hs]
    ring

private def scaledOperator : Module.End ℝ Functions := poleScale • renewalOperator

private theorem scaled_apply (f : Functions) :
    scaledOperator f = poleScale • renewalOperator f := rfl

private theorem scaled_symmetric (f g : Functions) :
    pairing (scaledOperator f) g = pairing f (scaledOperator g) := by
  rw [scaled_apply, scaled_apply, pairing_smul_left, pairing_smul_right, renewal_symmetric]

private theorem scaled_pairing_pole (f : Functions) :
    pairing (scaledOperator f) poleFunction = -pairing f poleFunction := by
  rw [scaled_apply, pairing_smul_left, pairing_pole, ← mul_assoc, mul_neg,
    mul_inv_cancel₀ poleScale_pos.ne', neg_one_mul]

private theorem scaled_power_symmetric (n : ℕ) (f g : Functions) :
    pairing ((scaledOperator ^ n) f) g = pairing f ((scaledOperator ^ n) g) := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ, Module.End.mul_apply, ih]
    conv_rhs => rw [pow_succ' scaledOperator n, Module.End.mul_apply]
    exact scaled_symmetric _ _

private theorem scaled_power_pairing_pole (n : ℕ) (f : Functions) :
    pairing ((scaledOperator ^ n) f) poleFunction = (-1 : ℝ) ^ n * pairing f poleFunction := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' scaledOperator n, Module.End.mul_apply, scaled_pairing_pole, ih, pow_succ']
    ring

private theorem scaled_power_pairing (n : ℕ) (f g : Functions) :
    pairing ((scaledOperator ^ n) f) g = poleScale ^ n * pairing ((renewalOperator ^ n) f) g := by
  rw [scaledOperator, smul_pow]
  exact pairing_smul_left _ _ _

private theorem pairing_one_one : pairing (1 : Functions) 1 = 1 := by
  rw [pairing_one, integrate_apply]
  simp

private theorem pole_norm_pos : 0 < pairing poleFunction poleFunction := by
  let c := integrate poleFunction
  have hc : 0 < c := by dsimp [c]; rw [poleFunction_integral]; exact inv_pos.mpr poleScale_pos
  have hp := pairing_self_nonneg (poleFunction - c • (1 : Functions))
  rw [pairing_sub_left, pairing_sub_right, pairing_smul_right, pairing_smul_left,
    pairing_sub_right, pairing_smul_right, pairing_one, pairing_comm 1 poleFunction,
    pairing_one, pairing_one_one] at hp
  change 0 ≤ pairing poleFunction poleFunction - c * c - c * (c - c * 1) at hp
  nlinarith

private def projectionCoeff : ℝ := pairing 1 poleFunction / pairing poleFunction poleFunction
private def residual : Functions := 1 - projectionCoeff • poleFunction
private def poleMass : ℝ := projectionCoeff * pairing 1 poleFunction

private theorem poleMass_pos : 0 < poleMass := by
  have h : 0 < pairing 1 poleFunction := by
    rw [pairing_comm, pairing_one, poleFunction_integral]
    exact inv_pos.mpr poleScale_pos
  exact mul_pos (div_pos h pole_norm_pos) h

private theorem residual_orthogonal : pairing residual poleFunction = 0 := by
  rw [residual, pairing_sub_left, pairing_smul_left, projectionCoeff,
    div_mul_cancel₀ _ pole_norm_pos.ne', sub_self]

private theorem scaled_renewal_decomposition (n : ℕ) :
    pairing ((scaledOperator ^ n) (1 : Functions)) 1 =
      (-1 : ℝ) ^ n * poleMass + pairing ((scaledOperator ^ n) residual) residual := by
  have h := scaled_power_pairing_pole n (1 : Functions)
  have hp := scaled_power_pairing_pole n poleFunction
  have hc : projectionCoeff * pairing poleFunction poleFunction = pairing 1 poleFunction :=
    div_mul_cancel₀ _ pole_norm_pos.ne'
  simp only [residual, map_sub, map_smul, pairing_sub_left, pairing_sub_right,
    pairing_smul_left, pairing_smul_right]
  rw [scaled_power_symmetric n poleFunction 1, pairing_comm poleFunction ((scaledOperator ^ n) 1),
    h, hp, poleMass]
  have hcancel : projectionCoeff * ((-1 : ℝ) ^ n * pairing poleFunction poleFunction) =
      (-1 : ℝ) ^ n * pairing 1 poleFunction := by
    rw [mul_left_comm, hc]
  rw [hcancel]
  ring

private def residualMoment (n : ℕ) : ℝ := pairing ((scaledOperator ^ n) residual) residual

private theorem scaled_gameCoeff (n : ℕ) :
    poleScale ^ n * gameCoeff (n + 1) = -((-1 : ℝ) ^ n * poleMass + residualMoment n) := by
  rw [residualMoment, ← scaled_renewal_decomposition, scaled_power_pairing, pairing_one,
    gameCoeff_eq_neg_renewalMoment, renewalMoment, mul_neg]

private theorem pairing_residual_powers (a b : ℕ) :
    pairing ((scaledOperator ^ a) residual) ((scaledOperator ^ b) residual) =
      residualMoment (a + b) := by
  rw [← scaled_power_symmetric, ← Module.End.mul_apply, ← pow_add, add_comm, residualMoment]

private theorem residualMoment_even_nonneg (m : ℕ) : 0 ≤ residualMoment (2 * m) := by
  rw [show 2 * m = m + m by omega, ← pairing_residual_powers]
  exact pairing_self_nonneg _

private theorem scaled_nonneg_of_orthogonal (f : Functions) (hf : pairing f poleFunction = 0) :
    0 ≤ pairing (scaledOperator f) f := by
  rw [scaled_apply, pairing_smul_left]
  exact mul_nonneg poleScale_pos.le (renewal_nonneg_of_orthogonal f hf)

-- Symmetry turns the second difference into the quadratic form of the scaled
-- operator on the difference of two powers applied to the residual vector.
private theorem residualMoment_odd_convex (m : ℕ) :
    0 ≤ residualMoment (2 * (m + 2) + 1) - 2 * residualMoment (2 * (m + 1) + 1) +
      residualMoment (2 * m + 1) := by
  let f := (scaledOperator ^ (m + 2)) residual - (scaledOperator ^ m) residual
  have hf : pairing f poleFunction = 0 := by
    simp [f, pairing_sub_left, scaled_power_pairing_pole, residual_orthogonal]
  have hn := scaled_nonneg_of_orthogonal f hf
  have hpair (a b : ℕ) :
      pairing (scaledOperator ((scaledOperator ^ a) residual)) ((scaledOperator ^ b) residual) =
        residualMoment (a + b + 1) := by
    rw [← Module.End.mul_apply, ← pow_succ', pairing_residual_powers]
    congr 1
    omega
  simp only [f, map_sub, pairing_sub_left, pairing_sub_right, hpair] at hn
  rw [show m + 2 + (m + 2) + 1 = 2 * (m + 2) + 1 by omega,
    show m + 2 + m + 1 = 2 * (m + 1) + 1 by omega,
    show m + (m + 2) + 1 = 2 * (m + 1) + 1 by omega,
    show m + m + 1 = 2 * m + 1 by omega] at hn
  linarith

/-- Odd coefficients are strictly negative by the positive pole mass and the
nonnegative even moments of the remaining component. -/
private theorem odd_coeff_negative (m : ℕ) : gameCoeff (2 * m + 1) < 0 := by
  have h := scaled_gameCoeff (2 * m)
  rw [show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, one_mul] at h
  have hs := pow_pos poleScale_pos (2 * m)
  by_contra! hn
  have hp := mul_nonneg hs.le hn
  linarith [residualMoment_even_nonneg m, poleMass_pos]

private def scaledEvenCoeff (m : ℕ) : ℝ := poleScale ^ (2 * m + 1) * gameCoeff (2 * m + 2)

private theorem scaledEvenCoeff_eq (m : ℕ) :
    scaledEvenCoeff m = poleMass - residualMoment (2 * m + 1) := by
  unfold scaledEvenCoeff
  rw [scaled_gameCoeff (2 * m + 1), pow_succ, pow_mul]
  norm_num
  ring

private theorem scaledEvenCoeff_concave (m : ℕ) :
    scaledEvenCoeff (m + 2) - scaledEvenCoeff (m + 1) ≤
      scaledEvenCoeff (m + 1) - scaledEvenCoeff m := by
  simp only [scaledEvenCoeff_eq]
  linarith [residualMoment_odd_convex m]

/-- The exact coefficients at ten and twelve fix the sign of the entire tail. -/
private theorem sharp_coefficient_tail :
    (∀ j : ℕ, 11 ≤ j → gameCoeff j < 0) ∧ 0 < gameCoeff 10 := by
  have h10 : 0 < gameCoeff 10 := by rw [exact_coefficients.1]; positivity
  have h12 : gameCoeff 12 < 0 := by
    rw [exact_coefficients.2]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hs4 : 0 < scaledEvenCoeff 4 := mul_pos (pow_pos poleScale_pos _) h10
  have hs5 : scaledEvenCoeff 5 < 0 := mul_neg_of_pos_of_neg (pow_pos poleScale_pos _) h12
  have hstep (m : ℕ) (hm : 4 ≤ m) : scaledEvenCoeff (m + 1) - scaledEvenCoeff m < 0 := by
    induction m, hm using Nat.le_induction with
    | base => exact sub_neg.mpr (hs5.trans hs4)
    | succ m _ ih => exact (scaledEvenCoeff_concave m).trans_lt ih
  have htail (m : ℕ) (hm : 5 ≤ m) : scaledEvenCoeff m < 0 := by
    induction m, hm using Nat.le_induction with
    | base => exact hs5
    | succ m hm ih => linarith [hstep m (by omega)]
  refine ⟨?_, h10⟩
  intro j hj
  by_cases hp : j % 2 = 1
  · rw [show j = 2 * (j / 2) + 1 by omega]
    exact odd_coeff_negative _
  · let m := (j - 2) / 2
    have heq : j = 2 * m + 2 := by dsimp [m]; omega
    have hneg := htail m (by omega)
    change poleScale ^ (2 * m + 1) * gameCoeff (2 * m + 2) < 0 at hneg
    rw [heq]
    exact neg_of_mul_neg_right hneg (pow_nonneg poleScale_pos.le _)

private theorem gameCoeff_succ (n : ℕ) :
    gameCoeff (n + 1) =
      ((kappa (n + 2) : ℝ) - (n + 2) * kappa (n + 1)) / (n + 2).factorial := by
  simp only [gameCoeff, gameSeries]
  rw [show (n + 2).factorial = (n + 2) * (n + 1).factorial from Nat.factorial_succ _]
  push_cast
  field_simp

private theorem rank_eleven_reversal : 11 * kappa 10 < kappa 11 := by
  have ⟨h10, h11, _, _⟩ := exact_counts
  have hk10 : kappa 10 = 813840 := (kappa_eq_computeCount 9).trans h10
  have hk11 : kappa 11 = 9057312 := (kappa_eq_computeCount 10).trans h11
  rw [hk10, hk11]
  decide

/-- The strict inequality holds at every rank from twelve, and reverses at eleven. -/
theorem flatBernoulli_sharp_threshold :
    (∀ n : ℕ, 12 ≤ n → kappa n < n * kappa (n - 1)) ∧
      11 * kappa 10 < kappa 11 := by
  have hc := sharp_coefficient_tail
  constructor
  · intro n hn
    let j := n - 2
    have hneg := hc.1 (j + 1) (by dsimp [j]; omega)
    rw [gameCoeff_succ] at hneg
    have hdenom : 0 < ((j + 2).factorial : ℝ) := by positivity
    have hr := sub_neg.mp (neg_of_div_neg_left hneg hdenom.le)
    have hn₁ : j + 1 = n - 1 := by dsimp [j]; omega
    have hn₂ : j + 2 = n := by dsimp [j]; omega
    have hk : kappa (j + 2) < (j + 2) * kappa (j + 1) := by exact_mod_cast hr
    rwa [hn₁, hn₂] at hk
  · exact rank_eleven_reversal

end
end Hetyei
