/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.Normed]
   utility: none
   digest: Classify the outer node of the anchored three-reading optimum under unequal tolerances. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter

open Set
open scoped Matrix.Norms.Operator
open AnchoredSamplingStability
open AnchoredSamplingUniqueness (legalRatios)

/-- The original inverse amplifies the box of three reading errors by this scaled norm. -/
def weightedCost (α β γ t x y : ℝ) : ℝ :=
  Real.pi * (t ^ 3 * ‖(samplingMatrix (![x, y] : Fin 2 → ℝ) t)⁻¹ *
    Matrix.diagonal (![α, β, γ] : Fin 3 → ℝ)‖)

private theorem weightedCost_nonneg {α β γ t x y : ℝ} (ht : 0 ≤ t) :
    0 ≤ weightedCost α β γ t x y :=
  mul_nonneg Real.pi_pos.le (mul_nonneg (pow_nonneg ht 3) (norm_nonneg _))

private def innerPart (α β t z : ℝ) : ℝ := (α + β) * triplePositiveFactor t z - α * t / (4*z)

private def outerPart (α γ t z : ℝ) : ℝ := (γ - α) * triplePositiveFactor t z + α * t / (4*z)

private def scalarCost (α β γ t x y : ℝ) : ℝ :=
  ((8 - 2 * (t*y)) * innerPart α β t x + (8 - 2 * (t*x)) * outerPart α γ t y) / (y - x)


private theorem weighted_norm_eq_row {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (w : n → ℝ) (row : m)
    (hdom : ∀ i j, ‖A i j‖₊ ≤ ‖A row j‖₊) :
    ‖A * Matrix.diagonal w‖ = ∑ j, ‖A row j‖ * ‖w j‖ := by
  let M := A * Matrix.diagonal w
  have hcol (i : m) (j : n) : ‖M i j‖₊ ≤ ‖M row j‖₊ := by
    simp only [M, Matrix.mul_diagonal, nnnorm_mul]
    exact mul_le_mul_of_nonneg_right (hdom i j) (by positivity)
  have hsup :
      (Finset.univ : Finset m).sup (fun i => ∑ j : n, ‖M i j‖₊) =
        ∑ j : n, ‖M row j‖₊ :=
    le_antisymm (Finset.sup_le fun i _ => Finset.sum_le_sum fun j _ => hcol i j)
      (Finset.le_sup (f := fun i : m => ∑ j : n, ‖M i j‖₊) (Finset.mem_univ row))
  change ‖M‖ = _
  rw [Matrix.linfty_opNorm_def, hsup]
  simp [M, Matrix.mul_diagonal]

private theorem weightedCost_eq_row {α β γ t x y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1) (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    weightedCost α β γ t x y =
      α * ‖tripleScaledRecovery t x y 1 0‖ + β * ‖tripleScaledRecovery t x y 1 1‖ +
        γ * ‖tripleScaledRecovery t x y 1 2‖ := by
  have h := weighted_norm_eq_row (tripleScaledRecovery t x y) (![α, β, γ] : Fin 3 → ℝ) 1
    (tripleScaledRecovery_middle ht hx hxy hy).1
  have hscaled : tripleScaledRecovery t x y =
      Real.pi • (t ^ 3 • (samplingMatrix (![x,y] : Fin 2 → ℝ) t)⁻¹) :=
    tripleScaledRecovery_eq_scaled_inv ht hx hxy hy
  rw [hscaled, Matrix.smul_mul, Matrix.smul_mul,
    norm_smul, norm_smul, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (pow_nonneg ht.1.le 3)] at h
  unfold weightedCost
  rw [h, Fin.sum_univ_three]
  rw [← hscaled]
  change ‖tripleScaledRecovery t x y 1 0‖ * ‖α‖ + ‖tripleScaledRecovery t x y 1 1‖ * ‖β‖ +
    ‖tripleScaledRecovery t x y 1 2‖ * ‖γ‖ = _
  rw [Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ, Real.norm_of_nonneg hγ]
  ring

theorem weightedCost_eq_scalar {α β γ t x y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1) (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    weightedCost α β γ t x y = scalarCost α β γ t x y := by
  have hty : t*y ≤ 1 := (mul_le_mul_of_nonneg_right ht.2 (hx.trans hxy).le).trans (by simpa using hy)
  have htx := (mul_le_mul_of_nonneg_left hxy.le ht.1.le).trans hty
  have hP (z : ℝ) : 0 ≤ triplePositiveFactor t z / (y-x) := by
    unfold triplePositiveFactor
    positivity
  rw [weightedCost_eq_row hα hβ hγ ht hx hxy hy,
    Real.norm_of_nonneg (tripleScaledRecovery_middle ht hx hxy hy).2]
  change _ + β * ‖(-(8-2*(t*y))) * (triplePositiveFactor t x / (y-x))‖ +
    γ * ‖(8-2*(t*x)) * (triplePositiveFactor t y / (y-x))‖ = _
  rw [neg_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg (by linarith) (hP x)),
    Real.norm_of_nonneg (mul_nonneg (by linarith) (hP y))]
  change α * ((8-2*(t*y)) * ((tripleAnchorFactor t x - tripleAnchorFactor t y)/(y-x)) -
      2*t*tripleAnchorFactor t y) + β * ((8-2*(t*y)) * (triplePositiveFactor t x/(y-x))) +
      γ * ((8-2*(t*x)) * (triplePositiveFactor t y/(y-x))) = _
  unfold scalarCost innerPart outerPart tripleAnchorFactor
  field_simp [hx.ne', (hx.trans hxy).ne', (sub_pos.mpr hxy).ne']
  ring

theorem weightedCost_lower {α β γ t x y : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1) (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    3*β/(x^2*(y-x)) ≤ weightedCost α β γ t x y := by
  have hty : t*y ≤ 1 := (mul_le_mul_of_nonneg_right ht.2 (hx.trans hxy).le).trans (by simpa using hy)
  have hP : 0 ≤ triplePositiveFactor t x / (y-x) := by unfold triplePositiveFactor; positivity
  rw [weightedCost_eq_row hα hβ.le hγ ht hx hxy hy]
  change _ ≤ _ + β * ‖(-(8-2*(t*y))) * (triplePositiveFactor t x / (y-x))‖ + _
  rw [neg_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg (by linarith) hP)]
  have hmiddle : 3*β/(x^2*(y-x)) ≤ β * ((8-2*(t*y)) * (triplePositiveFactor t x / (y-x))) := by
    unfold triplePositiveFactor
    have hden : 0 < x ^ 2 * (y-x) := by positivity
    rw [div_le_iff₀ hden]
    field_simp [hx.ne', (sub_pos.mpr hxy).ne']
    have hu : 0 ≤ (8-2*(t*y))*Real.sqrt (1-t*x) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    nlinarith only [hu, hty]
  exact hmiddle.trans (by
    have h₁ := mul_nonneg hα (norm_nonneg (tripleScaledRecovery t x y 1 0))
    have h₂ := mul_nonneg hγ (norm_nonneg (tripleScaledRecovery t x y 1 2))
    linarith only [h₁, h₂])
private def anchorContribution (s r : ℝ) : ℝ :=
  (8-2*s)*(triplePositiveFactor s r-s/(4*r))+(8-2*s*r)*s/4

private def unitNumerator (α β γ s r : ℝ) : ℝ :=
  α*anchorContribution s r + β*((8-2*s)*triplePositiveFactor s r) + (γ-α)*((8-2*s*r)*triplePositiveFactor s 1)

private theorem unitNumerator_strictly_decreases_of_positive {α β γ a b r : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpositive : 0 < α ∨ 0 < β ∨ 0 < γ) (hαγ : α ≤ γ)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hr : 0 < r) (hr₁ : r < 1) :
    unitNumerator α β γ b r < unitNumerator α β γ a r := by
  have hb₀ := ha.trans hab
  have ha₁ := hab.le.trans hb
  have hmaina : 0 < 8 - 2*a := by linarith
  have hmainb : 0 < 8 - 2*b := by linarith
  have htaila : 0 ≤ 8 - 2*a*r := by nlinarith [mul_nonneg ha.le (show 0 ≤ 1 - r by linarith)]
  have htailb : 0 ≤ 8 - 2*b*r := by nlinarith [mul_nonneg hb₀.le (show 0 ≤ 1 - r by linarith)]
  have hbeta (z : ℝ) (hz : 0 < z) : 0 < triplePositiveFactor a z := by unfold triplePositiveFactor; positivity
  have hmono (z : ℝ) (hz : 0 < z) : triplePositiveFactor b z ≤ triplePositiveFactor a z := by
    unfold triplePositiveFactor
    exact div_le_div_of_nonneg_right (add_le_add_right
      (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) hz.le])) 1) (by positivity)
  have hmiddle : (8-2*b)*triplePositiveFactor b r < (8-2*a)*triplePositiveFactor a r :=
    (mul_le_mul_of_nonneg_left (hmono r hr) hmainb.le).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (hbeta r hr))
  have htail : (8-2*b*r)*triplePositiveFactor b 1 < (8-2*a*r)*triplePositiveFactor a 1 :=
    (mul_le_mul_of_nonneg_left (hmono 1 zero_lt_one) htailb).trans_lt
      (mul_lt_mul_of_pos_right (by nlinarith [mul_pos (sub_pos.mpr hab) hr])
        (hbeta 1 zero_lt_one))
  have haar : 0 ≤ 1-a*r :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hr₁.le ha.le).trans (by simpa using ha₁))
  have hbbr : 0 ≤ 1-b*r :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hr₁.le hb₀.le).trans (by simpa using hb))
  let u := Real.sqrt (1-a*r)
  let v := Real.sqrt (1-b*r)
  have hu : u^2 = 1-a*r := Real.sq_sqrt haar
  have hv : v^2 = 1-b*r := Real.sq_sqrt hbbr
  have huv : v ≤ u := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) hr.le])
  have hu₁ : u ≤ 1 := (Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg ha.le hr.le] : 1-a*r ≤ 1)).trans_eq Real.sqrt_one
  have hv₁ : v ≤ 1 := huv.trans hu₁
  have hdiff : (b-a)*r/2 ≤ u-v := by
    nlinarith only [hu, hv, mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2-u-v by linarith)]
  let E (s : ℝ) := triplePositiveFactor s r - s/(4*r)
  have hea : 0 ≤ E a := by
    change 0 ≤ (1+u)/(2*r^2)-a/(4*r)
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (show 0 < 4*r by positivity) (show 0 < 2*r^2 by positivity)).2
    have h₁ : (a*r)*r ≤ 1*r := mul_le_mul_of_nonneg_right (sub_nonneg.mp haar) hr.le
    have h₂ : 0 ≤ u*r := mul_nonneg (Real.sqrt_nonneg _) hr.le
    nlinarith only [h₁, h₂, hr]
  have hedge : (b-a)/(2*r) ≤ E a - E b := by
    change (b-a)/(2*r) ≤ ((1+u)/(2*r^2)-a/(4*r)) - ((1+v)/(2*r^2)-b/(4*r))
    have hshape : ((b-a)*r/2)/(2*r^2) = (b-a)/(4*r) := by field_simp [hr.ne']; ring
    have hbound := div_le_div_of_nonneg_right hdiff (show 0 ≤ 2*r^2 by positivity)
    rw [hshape] at hbound
    calc (b-a)/(2*r) = (b-a)/(4*r)+(b-a)/(4*r) := by ring
      _ ≤ (u-v)/(2*r^2)+(b-a)/(4*r) := add_le_add_left hbound _
      _ = _ := by ring
  have hx : 2*(b-a) < 6*((b-a)/(2*r)) := by
    have hrden : 0 < 2*r := by positivity
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hrden).2
    nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < 1-r by linarith), hab]
  have hdrop : 6*((b-a)/(2*r)) ≤ (8-2*b)*(E a-E b) := by
    refine (mul_le_mul_of_nonneg_right (show 6 ≤ 8-2*b by linarith) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left hedge hmainb.le
  have hgain : (8-2*b*r)*b/4 - (8-2*a*r)*a/4 ≤ 2*(b-a) := by
    nlinarith only [mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hab.le))
      (show 0 ≤ b+a by linarith)]
  have hA : anchorContribution b r < anchorContribution a r := by
    unfold anchorContribution
    change (8-2*b)*E b+(8-2*b*r)*b/4 < (8-2*a)*E a+(8-2*a*r)*a/4
    have hcoef := mul_le_mul_of_nonneg_right
      (show 8-2*b ≤ 8-2*a by linarith) hea
    nlinarith only [hx, hdrop, hgain, hcoef]
  by_cases hαpos : 0 < α
  · exact add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hA hαpos)
        (mul_le_mul_of_nonneg_left hmiddle.le hβ))
      (mul_le_mul_of_nonneg_left htail.le (sub_nonneg.mpr hαγ))
  rcases hpositive with hcontra | hβpos | hγpos
  · exact (hαpos hcontra).elim
  · exact add_lt_add_of_lt_of_le
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hA.le hα)
        (mul_lt_mul_of_pos_left hmiddle hβpos))
      (mul_le_mul_of_nonneg_left htail.le (sub_nonneg.mpr hαγ))
  · exact add_lt_add_of_le_of_lt
      (add_le_add (mul_le_mul_of_nonneg_left hA.le hα)
        (mul_le_mul_of_nonneg_left hmiddle.le hβ))
      (mul_lt_mul_of_pos_left htail (by linarith))

private theorem endpointRatio_improves {a k x A : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (hx : x < 1) :
    ∃ y, x < y ∧ y < 1 ∧
      (A + outerPart a (a-k) 1 y)/(y-x) < (A + outerPart a (a-k) 1 1)/(1-x) := by
  let d := 1 - x
  have hd : 0 < d := sub_pos.mpr hx
  let B := d*a/2 + |A + outerPart a (a-k) 1 1| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let s := min (1/2 : ℝ) (min (d/2) (d*k/(4*B)))
  have hs : 0 < s := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hs₁ : s ≤ 1/2 := min_le_left _ _
  have hsd : s ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsk : s ≤ d*k/(4*B) := (min_le_right _ _).trans (min_le_right _ _)
  have hs_sq : s^2 ≤ s := by nlinarith only [mul_nonneg hs.le (show 0 ≤ 1 - s by linarith)]
  let y := 1-s^2
  have hyhalf : 1/2 ≤ y := by dsimp [y]; linarith
  have hy : 0 < y := by linarith
  have hy₁ : y < 1 := by dsimp [y]; nlinarith only [sq_pos_of_pos hs]
  have hxy : x < y := by dsimp [y]; dsimp [d] at hsd; linarith
  have hq : Real.sqrt (1 - 1*y) = s := by
    rw [one_mul, show 1-y = s^2 by dsimp [y]; ring, Real.sqrt_sq_eq_abs, abs_of_pos hs]
  have hD : outerPart a (a-k) 1 y - outerPart a (a-k) 1 1 = -(k*s)/(2*y^2) - k*(1-y^2)/(2*y^2) + a*s^2/(4*y) := by
    unfold outerPart triplePositiveFactor
    rw [hq]
    norm_num
    field_simp [hy.ne']
    dsimp [y]
    ring
  have hfirst : k*s/2 ≤ k*s/(2*y^2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith only [hy₁, mul_nonneg hy.le (show 0 ≤ 1-y by linarith)]
  have hsecond : 0 ≤ k*(1-y^2)/(2*y^2) := by
    have : 0 ≤ 1-y^2 := by nlinarith only [hy₁, mul_nonneg hy.le (show 0 ≤ 1-y by linarith)]
    positivity
  have hthird : a*s^2/(4*y) ≤ a*s^2/2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hDle : outerPart a (a-k) 1 y - outerPart a (a-k) 1 1 ≤ -k*s/2 + a*s^2/2 := by
    rw [hD]
    have hn : -(k*s)/(2*y^2) ≤ -k*s/2 := by
      rw [neg_div, neg_mul, neg_div]
      exact neg_le_neg hfirst
    exact add_le_add (sub_le_self _ hsecond |>.trans hn) hthird
  have hh : d * (outerPart a (a-k) 1 y - outerPart a (a-k) 1 1) + s^2 * (A + outerPart a (a-k) 1 1) ≤
      -(d*k*s/2) + s^2 * B := by
    have h₁ := mul_le_mul_of_nonneg_left hDle hd.le
    have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (A + outerPart a (a-k) 1 1)) (sq_nonneg s)
    dsimp [B]
    linarith only [h₁, h₂, sq_nonneg s]
  have hmul : s * B ≤ d*k/4 := by
    have hh := (le_div_iff₀ (show 0 < 4*B by positivity)).mp hsk
    linarith
  have hneg : d * (outerPart a (a-k) 1 y - outerPart a (a-k) 1 1) + s^2 * (A + outerPart a (a-k) 1 1) < 0 :=
    hh.trans_lt (by
      have h₁ := mul_le_mul_of_nonneg_left hmul hs.le
      have h₂ : 0 < d*k*s := by positivity
      nlinarith only [h₁, h₂])
  refine ⟨y, hxy, hy₁, ?_⟩
  rw [div_lt_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hx)]
  have hdif : y-x = d-s^2 := by dsimp [y, d]; ring
  rw [hdif]
  change (A + outerPart a (a-k) 1 y)*d < _
  linarith only [hneg]

private theorem scalarCost_ray {α β γ t x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    scalarCost α β γ t x y =
      unitNumerator α β γ (t*y) (x/y) / ((1-x/y) * y^3) := by
  have hy := hx.trans hxy
  have hr : x/y ≠ 0 := (div_pos hx hy).ne'
  have he : t * y * (x / y) = t*x := by field_simp [hy.ne']
  unfold scalarCost innerPart outerPart unitNumerator anchorContribution triplePositiveFactor
  simp only [mul_one, one_pow, he]
  field_simp [hx.ne', hy.ne', (sub_pos.mpr hxy).ne']
  ring

private theorem boundary_of_decreasing_numerator {α β γ t x y : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht : t ∈ Ioc 0 1) (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hscale : unitNumerator α β γ t (x/y) < unitNumerator α β γ (t*y) (x/y)) :
    weightedCost α β γ t (x/y) 1 < weightedCost α β γ t x y := by
  have hy₀ := hx.trans hxy
  have hr : 0 < x/y := div_pos hx hy₀
  have hr₁ : x/y < 1 := (div_lt_one hy₀).2 hxy
  have hunit (s : ℝ) : scalarCost α β γ s (x/y) 1 = unitNumerator α β γ s (x/y)/(1-x/y) := by
    simpa using scalarCost_ray (α := α) (β := β) (γ := γ) (t := s) hr hr₁
  rw [weightedCost_eq_scalar hα hβ hγ ht hr hr₁ le_rfl,
    weightedCost_eq_scalar hα hβ hγ ht hx hxy hy.le, hunit t, scalarCost_ray hx hxy]
  have hden : 0 < 1 - x/y := sub_pos.mpr hr₁
  have hnonneg : 0 ≤ unitNumerator α β γ (t*y) (x/y) := by
    have hty : t*y ∈ Ioc 0 1 := ⟨mul_pos ht.1 hy₀,
      (mul_le_mul_of_nonneg_right ht.2 hy₀.le).trans (by simpa using hy.le)⟩
    have hcost : 0 ≤ weightedCost α β γ (t*y) (x/y) 1 := weightedCost_nonneg hty.1.le
    rw [weightedCost_eq_scalar hα hβ hγ hty hr hr₁ le_rfl, hunit (t*y)] at hcost
    simpa using (le_div_iff₀ hden).mp hcost
  exact (div_lt_div_of_pos_right hscale hden).trans_le
    (div_le_div_of_nonneg_left hnonneg (by positivity)
      (by simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy₀.le hy.le 3) hden.le))

private theorem boundary_beats_inside {α β γ t x y : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hpositive : 0 < α ∨ 0 < β ∨ 0 < γ) (hαγ : α ≤ γ)
    (ht : t ∈ Ioc 0 1) (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    weightedCost α β γ t (x/y) 1 < weightedCost α β γ t x y := by
  have hy₀ := hx.trans hxy
  have hr : 0 < x/y := div_pos hx hy₀
  have hr₁ : x/y < 1 := (div_lt_one hy₀).2 hxy
  have hscale := unitNumerator_strictly_decreases_of_positive hα hβ hpositive hαγ
    (mul_pos ht.1 hy₀) (by nlinarith [mul_pos ht.1 (sub_pos.mpr hy)]) ht.2 hr hr₁
  exact boundary_of_decreasing_numerator hα hβ hγ ht hx hxy hy hscale

private theorem interior_beats_boundary {α β γ x : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hγα : γ < α)
    (hx : 0 < x) (hx₁ : x < 1) :
    ∃ y, x < y ∧ y < 1 ∧ weightedCost α β γ 1 x y < weightedCost α β γ 1 x 1 := by
  obtain ⟨y, hxy, hy, hlt⟩ := endpointRatio_improves (x := x)
    (A := innerPart α β 1 x) hα (sub_pos.mpr hγα) hx₁
  rw [sub_sub_cancel] at hlt
  refine ⟨y, hxy, hy, ?_⟩
  have hscale : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  rw [weightedCost_eq_scalar hα hβ hγ hscale hx hxy hy.le,
    weightedCost_eq_scalar hα hβ hγ hscale hx hx₁ le_rfl]
  have he (z : ℝ) (hxz : x < z) : scalarCost α β γ 1 x z =
      (8-2*x) * ((innerPart α β 1 x + outerPart α γ 1 z)/(z-x)) - 2*innerPart α β 1 x := by
    unfold scalarCost
    simp only [one_mul]
    field_simp [(sub_pos.mpr hxz).ne']
    ring
  rw [he y hxy, he 1 hx₁]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left hlt (by linarith)) _

theorem weightedCost_continuousOn {α β γ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1) :
    ContinuousOn (fun z : ℝ × ℝ => weightedCost α β γ t z.1 z.2) legalRatios := by
  apply ContinuousOn.congr _ (fun z hz => weightedCost_eq_scalar hα hβ hγ ht hz.1 hz.2.1 hz.2.2)
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have h₁ : z.1 ≠ 0 := hz.1.ne'
  have h₂ : z.2 ≠ 0 := (hz.1.trans hz.2.1).ne'
  have hgap : z.2-z.1 ≠ 0 := (sub_pos.mpr hz.2.1).ne'
  unfold scalarCost innerPart outerPart triplePositiveFactor
  fun_prop (disch := positivity)

private theorem weightedCost_attains {α β γ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 1) :
    ∃ z ∈ legalRatios, IsMinOn (fun z : ℝ × ℝ => weightedCost α β γ t z.1 z.2) legalRatios z := by
  let objective (z : ℝ × ℝ) := weightedCost α β γ t z.1 z.2
  let base : ℝ × ℝ := (1/2, 1)
  let δ : ℝ := min (1/4) (3*β/(1+objective base))
  have hbase_nonneg : 0 ≤ objective base := weightedCost_nonneg ht.1.le
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let K := {z : ℝ × ℝ | δ ≤ z.1 ∧ δ ≤ z.2-z.1 ∧ z.2 ≤ 1}
  have hsubset : K ⊆ legalRatios := fun z hz =>
    ⟨hδ.trans_le hz.1, sub_pos.mp (hδ.trans_le hz.2.1), hz.2.2⟩
  have hbaseK : base ∈ K := by
    have hb : δ ≤ 1/4 := min_le_left _ _
    change δ ≤ (1/2 : ℝ) ∧ δ ≤ 1 - (1/2 : ℝ) ∧ (1 : ℝ) ≤ 1
    exact ⟨by linarith, by linarith, le_rfl⟩
  have hclosed : IsClosed K := by
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
        (isClosed_le continuous_snd continuous_const))
  have hins : K ⊆ Icc (0 : ℝ × ℝ) 1 := by
    intro z hz
    have hz' := hsubset hz
    exact ⟨⟨hz'.1.le, (hz'.1.trans hz'.2.1).le⟩, ⟨hz'.2.1.le.trans hz'.2.2, hz'.2.2⟩⟩
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc.of_isClosed_subset hclosed hins).exists_isMinOn
    ⟨base, hbaseK⟩ ((weightedCost_continuousOn hα hβ.le hγ ht).mono hsubset)
  refine ⟨z, hsubset hz, fun w hw => ?_⟩
  by_cases hwK : w ∈ K
  · exact hmin hwK
  have hwx : w.1 < 1 := hw.2.1.trans_le hw.2.2
  have hgap₀ := sub_pos.mpr hw.2.1
  have hgap₁ : w.2 - w.1 ≤ 1 := by linarith [hw.1, hw.2.2]
  have hsq : w.1 ^ 2 ≤ w.1 := by nlinarith [mul_nonneg hw.1.le (sub_nonneg.mpr hwx.le)]
  have hprod_x : w.1 ^ 2 * (w.2-w.1) ≤ w.1 :=
    (mul_le_mul_of_nonneg_left hgap₁ (sq_nonneg w.1)).trans (by simpa using hsq)
  have hprod_gap : w.1 ^ 2 * (w.2-w.1) ≤ w.2-w.1 :=
    (mul_le_mul_of_nonneg_right (hsq.trans hwx.le) hgap₀.le).trans_eq (one_mul _)
  have hprod : w.1 ^ 2 * (w.2-w.1) < δ := by
    by_contra! hcontra
    exact hwK ⟨hcontra.trans hprod_x, hcontra.trans hprod_gap, hw.2.2⟩
  have hsmall : w.1 ^ 2 * (w.2-w.1) < 3*β/(1+objective base) :=
    hprod.trans_le (min_le_right _ _)
  have hblt : 1 + objective base < 3*β/(w.1^2*(w.2-w.1)) :=
    (lt_div_iff₀ (mul_pos (pow_pos hw.1 2) hgap₀)).2
      (by simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < 1+objective base)).1 hsmall)
  exact (hmin hbaseK).trans ((by linarith : objective base ≤ 1+objective base).trans
    (hblt.le.trans (weightedCost_lower hα hβ hγ ht hw.1 hw.2.1 hw.2.2)))

private theorem outer_endpoint_of_minimum {α β γ t : ℝ} {z : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hpositive : 0 < α ∨ 0 < β ∨ 0 < γ) (hαγ : α ≤ γ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun z => weightedCost α β γ t z.1 z.2) legalRatios z) : z.2 = 1 := by
  rcases hz.2.2.lt_or_eq with hlt | heq
  · have hy := hz.1.trans hz.2.1
    have hbetter := boundary_beats_inside hα hβ hγ hpositive hαγ ht hz.1 hz.2.1 hlt
    have hlegal : (z.1 / z.2, 1) ∈ legalRatios :=
      ⟨div_pos hz.1 hy, (div_lt_one hy).2 hz.2.1, le_rfl⟩
    exact False.elim (not_lt_of_ge (hm hlegal) hbetter)
  · exact heq

private theorem outer_endpoint_excluded_at_one {α β γ : ℝ} {z : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hγα : γ < α)
    (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun z => weightedCost α β γ 1 z.1 z.2) legalRatios z) : z.2 < 1 := by
  rcases hz.2.2.lt_or_eq with hlt | heq
  · exact hlt
  obtain ⟨y, hxy, hy, hlt⟩ :=
    interior_beats_boundary hα hβ hγ hγα hz.1 (hz.2.1.trans_eq heq)
  have h := hm (show (z.1, y) ∈ legalRatios from ⟨hz.1, hxy, hy.le⟩)
  exact False.elim (not_lt_of_ge (by simpa [heq] using h) hlt)

theorem weighted_outer_endpoint_at_one_of_minimum {α β γ : ℝ} {z : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hpositive : 0 < α ∨ 0 < β ∨ 0 < γ)
    (hz : z ∈ legalRatios)
    (hm : IsMinOn (fun z => weightedCost α β γ 1 z.1 z.2) legalRatios z) :
    z.2 = 1 ↔ α ≤ γ := by
  refine ⟨?_, fun h => outer_endpoint_of_minimum hα hβ hγ hpositive h
    ⟨zero_lt_one, le_rfl⟩ hz hm⟩
  intro heq
  by_contra! hγα
  exact (outer_endpoint_excluded_at_one hα hβ hγ hγα hz hm).ne heq

/-- Every scale has an optimal design. All optima reach the largest available depth at every
scale exactly when the outer reading tolerance is at least the anchor tolerance. -/
theorem weighted_outer_endpoint_criterion {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) :
    let cost := fun p : ℝ × (ℝ × ℝ) => weightedCost α β γ p.1 p.2.1 p.2.2
    let optimal (t : ℝ) (z : ℝ × ℝ) :=
      z ∈ legalRatios ∧ IsMinOn (fun z => cost (t, z)) legalRatios z
    (∀ t ∈ Ioc (0 : ℝ) 1, ∃ z, optimal t z) ∧
    ((∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, optimal t z → z.2 = 1) ↔ α ≤ γ) ∧
    (γ < α → ∀ z, optimal 1 z → z.2 < 1) := by
  dsimp only
  have hat (t : ℝ) (ht : t ∈ Ioc 0 1) := weightedCost_attains hα hβ hγ ht
  refine ⟨hat, ⟨?_, ?_⟩, fun hγα _ hz =>
    outer_endpoint_excluded_at_one hα hβ.le hγ hγα hz.1 hz.2⟩
  · intro hone
    have h₁ : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
    obtain ⟨z, hz⟩ := hat 1 h₁
    exact (weighted_outer_endpoint_at_one_of_minimum hα hβ.le hγ (Or.inr (Or.inl hβ)) hz.1 hz.2).mp
      (hone 1 h₁ z hz)
  · intro hαγ t ht z hz
    exact outer_endpoint_of_minimum hα hβ.le hγ (Or.inr (Or.inl hβ)) hαγ ht hz.1 hz.2


private lemma sqrt_lower {z : ℝ} (hz : z ≤ 1/2) :
    (2/3 : ℝ) ≤ Real.sqrt (1-z) := by
  exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)

private lemma sqrt_gap {z r : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1/2)
    (hr₁ : r ≤ 1) :
    Real.sqrt (1-z*r) - Real.sqrt (1-z) ≤ 3/4 * (z*(1-r)) := by
  have hzr : z*r ≤ z := by
    simpa using mul_le_mul_of_nonneg_left hr₁ hz
  have hgap : 0 ≤ Real.sqrt (1-z*r) - Real.sqrt (1-z) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hp := sqrt_lower (hzr.trans hz₁)
  have hq := sqrt_lower hz₁
  have hsum : 1 ≤ (3/4 : ℝ) * (Real.sqrt (1-z*r) + Real.sqrt (1-z)) := by linarith
  have heq : (Real.sqrt (1-z*r) - Real.sqrt (1-z)) *
      (Real.sqrt (1-z*r) + Real.sqrt (1-z)) = z*(1-r) := by
    rw [sub_mul, mul_add, mul_add]
    have hp' := Real.sq_sqrt (show 0 ≤ 1-z*r by linarith)
    have hq' := Real.sq_sqrt (show 0 ≤ 1-z by linarith)
    nlinarith only [hp', hq']
  calc
    _ = (Real.sqrt (1-z*r) - Real.sqrt (1-z)) * 1 := (mul_one _).symm
    _ ≤ (Real.sqrt (1-z*r) - Real.sqrt (1-z)) *
        (3/4 * (Real.sqrt (1-z*r) + Real.sqrt (1-z))) :=
      mul_le_mul_of_nonneg_left hsum hgap
    _ = _ := by rw [← heq]; ring

private def rootSum (a b r : ℝ) : ℝ :=
  Real.sqrt (1-a*r) + Real.sqrt (1-b*r)

private lemma rootSum_ge {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha₁ : a ≤ 1/2) (hb₁ : b ≤ 1/2) (hr : r ≤ 1) :
    4/3 ≤ rootSum a b r := by
  have har : a*r ≤ a := by simpa using mul_le_mul_of_nonneg_left hr ha
  have hbr : b*r ≤ b := by simpa using mul_le_mul_of_nonneg_left hr hb
  have h₁ := sqrt_lower (har.trans ha₁)
  have h₂ := sqrt_lower (hbr.trans hb₁)
  unfold rootSum
  linarith

private lemma reciprocal_rootSum_gap {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha₁ : a ≤ 1/2) (hb₁ : b ≤ 1/2) (hr₁ : r ≤ 1) :
    2 / rootSum a b 1 - 2 / rootSum a b r ≤ 1-r := by
  have h₁ := rootSum_ge ha hb ha₁ hb₁ (le_rfl (a := (1 : ℝ)))
  have hr := rootSum_ge ha hb ha₁ hb₁ hr₁
  have h₁pos : 0 < rootSum a b 1 := by linarith
  have hrpos : 0 < rootSum a b r := by linarith
  have hgap : rootSum a b r - rootSum a b 1 ≤ 3/4 * (1-r) := by
    have hga := sqrt_gap ha ha₁ hr₁
    have hgb := sqrt_gap hb hb₁ hr₁
    have hscale : (a+b)*(1-r) ≤ 1-r := by
      simpa using mul_le_mul_of_nonneg_right
        (show a+b ≤ 1 by linarith) (sub_nonneg.mpr hr₁)
    simp only [rootSum, mul_one]
    nlinarith only [hga, hgb, hscale]
  have hprod : (16/9 : ℝ) ≤ rootSum a b 1 * rootSum a b r := by
    exact (show (16/9 : ℝ) = (4/3)*(4/3) by norm_num).le.trans
      (mul_le_mul h₁ hr (by norm_num) h₁pos.le)
  have hprod' := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hr₁)
  have hdiv : 2 / rootSum a b 1 - 2 / rootSum a b r =
      2 * (rootSum a b r - rootSum a b 1) / (rootSum a b 1 * rootSum a b r) := by
    field_simp [h₁pos.ne', hrpos.ne']
  rw [hdiv, div_le_iff₀ (mul_pos h₁pos hrpos)]
  nlinarith only [hgap, hprod', hr₁]

private lemma anchorFactor_sub {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha₁ : a ≤ 1/2) (hb₁ : b ≤ 1/2) (hz : 0 < z) (hz₁ : z ≤ 1) :
    tripleAnchorFactor a z - tripleAnchorFactor b z =
      (b-a)*(1+2/rootSum a b z)/(4*z) := by
  have haz : a*z ≤ a := by simpa using mul_le_mul_of_nonneg_left hz₁ ha
  have hbz : b*z ≤ b := by simpa using mul_le_mul_of_nonneg_left hz₁ hb
  have hs := rootSum_ge ha hb ha₁ hb₁ hz₁
  have hsp : 0 < rootSum a b z := by linarith
  have hsqrt : Real.sqrt (1-a*z) - Real.sqrt (1-b*z) = (b-a)*z/rootSum a b z := by
    apply (eq_div_iff hsp.ne').2
    have hsq₁ := Real.sq_sqrt (show 0 ≤ 1-a*z by linarith)
    have hsq₂ := Real.sq_sqrt (show 0 ≤ 1-b*z by linarith)
    unfold rootSum
    nlinarith only [hsq₁, hsq₂]
  unfold tripleAnchorFactor
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability.triplePositiveFactor
  have hrewrite :
      (1 + Real.sqrt (1-a*z))/(2*z^2) - a/(4*z) -
      ((1 + Real.sqrt (1-b*z))/(2*z^2) - b/(4*z)) =
      (Real.sqrt (1-a*z) - Real.sqrt (1-b*z))/(2*z^2) + (b-a)/(4*z) := by ring
  rw [hrewrite, hsqrt]
  field_simp [hsp.ne', hz.ne']
  ring

private lemma anchorFactor_ge {a r : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1/2)
    (hr : 0 < r) (hr₁ : r ≤ 1) :
    tripleAnchorFactor a 1 ≤ tripleAnchorFactor a r := by
  have har : a*r ≤ a := by simpa using mul_le_mul_of_nonneg_left hr₁ ha
  have hroot : Real.sqrt (1-a*1) ≤ Real.sqrt (1-a*r) := Real.sqrt_le_sqrt (by linarith)
  rw [tripleAnchorFactor_eq (by norm_num : (0 : ℝ) < 1) (by linarith),
    tripleAnchorFactor_eq hr (by linarith)]
  apply div_le_div₀ (by positivity)
  · gcongr
  · positivity
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    gcongr

private lemma halfScale_anchor_comparison {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb₁ : b ≤ 1/2) (hr : 0 < r) (hr₁ : r < 1) :
    (8-2*b)*tripleAnchorFactor b r - (8-2*b*r)*tripleAnchorFactor b 1 <
    (8-2*a)*tripleAnchorFactor a r - (8-2*a*r)*tripleAnchorFactor a 1 := by
  have hb := ha.trans hab.le
  have ha₁ := hab.le.trans hb₁
  let F := tripleAnchorFactor
  let U (z : ℝ) := 1 + 2/rootSum a b z
  have hg := reciprocal_rootSum_gap ha hb ha₁ hb₁ hr₁.le
  have hUgap : U 1 - U r ≤ 1-r := by
    dsimp [U]
    linarith
  have hS₁ := rootSum_ge ha hb ha₁ hb₁ (le_rfl (a := (1 : ℝ)))
  have hspos : 0 < rootSum a b 1 := by linarith
  have hsle : rootSum a b 1 ≤ 2 := by
    have ha' : Real.sqrt (1-a*1) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1-a*1 ≤ 1 by linarith)
    have hb' : Real.sqrt (1-b*1) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1-b*1 ≤ 1 by linarith)
    unfold rootSum
    linarith
  have hU₁ : 2 ≤ U 1 := by
    have hlo : 1 ≤ 2 / rootSum a b 1 :=
      (le_div_iff₀ hspos).2 (by simpa using hsle)
    dsimp only [U]
    linarith
  have hstep : 6*(1-r) ≤ (8-2*b) - r*(8-2*b*r) := by
    have h₁ : b*(1+r) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (show 1+r ≤ 2 by linarith) hb
      linarith
    nlinarith only [mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ 1-b*(1+r) by linarith)]
  have hlarge : 12*(1-r) ≤ ((8-2*b) - r*(8-2*b*r))*U 1 := by
    have hnonneg : 0 ≤ 6*(1-r) := by positivity
    have h := mul_le_mul hstep hU₁ (by norm_num) (hnonneg.trans hstep)
    nlinarith only [h]
  have hloss : (8-2*b)*(U 1-U r) ≤ 8*(1-r) := by
    refine (mul_le_mul_of_nonneg_left hUgap (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hr₁.le)
  have hu : (8-2*b*r)*r*U 1 ≤ (8-2*b)*U r := by
    nlinarith only [hlarge, hloss, hr₁]
  have hF₁ : 0 < F a 1 := by
    change 0 < tripleAnchorFactor a 1
    rw [tripleAnchorFactor_eq (by norm_num) (by linarith)]
    have := Real.sqrt_nonneg (1-a*1)
    positivity
  have hF : r * F a 1 < F a r := by
    calc
      r * F a 1 < 1 * F a 1 := mul_lt_mul_of_pos_right hr₁ hF₁
      _ ≤ F a r := by simpa [F] using anchorFactor_ge ha ha₁ hr hr₁.le
  have hdiff₁ : F a 1-F b 1 = (b-a)*U 1/4 := by
    simpa [F, U] using anchorFactor_sub ha hb ha₁ hb₁ (by norm_num : (0 : ℝ) < 1) le_rfl
  have hdiffr : F a r-F b r = (b-a)*U r/(4*r) :=
    anchorFactor_sub ha hb ha₁ hb₁ hr hr₁.le
  have hweighted : (8-2*b*r)*(F a 1-F b 1) ≤ (8-2*b)*(F a r-F b r) := by
    rw [hdiff₁, hdiffr]
    have hi := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hab.le)
    apply (le_of_mul_le_mul_right _ (show 0 < 4*r by positivity))
    calc
      _ = (8-2*b*r)*r*U 1*(b-a) := by ring
      _ ≤ (8-2*b)*U r*(b-a) := hi
      _ = _ := by field_simp [hr.ne']
  have hbase : 0 < 2*(b-a)*(F a r-r*F a 1) := by positivity
  change (8-2*b)*F b r - (8-2*b*r)*F b 1 < (8-2*a)*F a r - (8-2*a*r)*F a 1
  nlinarith only [hbase, hweighted]

private lemma unitNumerator_decomposition (α β γ s r : ℝ) :
    unitNumerator α β γ s r =
      unitNumerator 0 β γ s r +
        α *((8-2*s)*tripleAnchorFactor s r - (8-2*s*r)*tripleAnchorFactor s 1) := by
  simp only [unitNumerator, zero_mul, zero_add, sub_zero, anchorContribution,
    tripleAnchorFactor, mul_one]
  ring

private lemma unitNumerator_early_decreases {α β γ a b r : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hpositive : 0 < α ∨ 0 < β ∨ 0 < γ)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2) (hr : 0 < r) (hr₁ : r < 1) :
    unitNumerator α β γ b r < unitNumerator α β γ a r := by
  rw [unitNumerator_decomposition α β γ b r, unitNumerator_decomposition α β γ a r]
  have hanchor := halfScale_anchor_comparison ha.le hab hb hr hr₁
  by_cases hreads : 0 < β ∨ 0 < γ
  · exact add_lt_add_of_lt_of_le
      (unitNumerator_strictly_decreases_of_positive le_rfl hβ (Or.inr hreads) hγ
        ha hab (by linarith) hr hr₁)
      (mul_le_mul_of_nonneg_left hanchor.le hα)
  have hβ₀ : β = 0 := le_antisymm (le_of_not_gt (fun h => hreads (Or.inl h))) hβ
  have hγ₀ : γ = 0 := le_antisymm (le_of_not_gt (fun h => hreads (Or.inr h))) hγ
  have hαpos := hpositive.resolve_right hreads
  simp only [hβ₀, hγ₀, unitNumerator, zero_mul, sub_zero, zero_add, add_zero]
  exact mul_lt_mul_of_pos_left hanchor hαpos

private theorem boundary_beats_inside_early {α β γ t x y : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hpositive : 0 < α ∨ 0 < β ∨ 0 < γ)
    (ht : t ∈ Ioc 0 (1/2 : ℝ)) (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    weightedCost α β γ t (x/y) 1 < weightedCost α β γ t x y := by
  have hy₀ := hx.trans hxy
  have hr : 0 < x/y := div_pos hx hy₀
  have hr₁ : x/y < 1 := (div_lt_one hy₀).2 hxy
  have hscale := unitNumerator_early_decreases hα hβ hγ hpositive
    (mul_pos ht.1 hy₀) (by nlinarith [mul_pos ht.1 (sub_pos.mpr hy)]) ht.2 hr hr₁
  have ht₁ : t ∈ Ioc 0 (1 : ℝ) := ⟨ht.1, by linarith [ht.2]⟩
  exact boundary_of_decreasing_numerator hα hβ hγ ht₁ hx hxy hy hscale

/-- At scales through one half, increasing the outer ratio at fixed inner-to-outer
ratio strictly improves the weighted three-reading design. -/
theorem weighted_outer_early_scale_of_positive {α β γ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hpositive : 0 < α ∨ 0 < β ∨ 0 < γ)
    (ht : t ∈ Ioc 0 (1/2 : ℝ)) :
    let cost := fun p : ℝ × (ℝ × ℝ) => weightedCost α β γ p.1 p.2.1 p.2.2
    (∀ x y : ℝ, 0 < x → x < y → y < 1 → cost (t, (x/y, 1)) < cost (t, (x, y))) ∧
    (∀ z : ℝ × ℝ, z ∈ legalRatios →
      IsMinOn (fun z => cost (t, z)) legalRatios z → z.2 = 1) := by
  dsimp only
  refine ⟨fun x y => boundary_beats_inside_early hα hβ hγ hpositive ht, ?_⟩
  intro z hz hmin
  rcases hz.2.2.lt_or_eq with hlt | heq
  · have hy := hz.1.trans hz.2.1
    have hcompetitor : (z.1/z.2,1) ∈ legalRatios :=
      ⟨div_pos hz.1 hy, (div_lt_one hy).2 hz.2.1, le_rfl⟩
    exact False.elim (not_lt_of_ge (hmin hcompetitor)
      (boundary_beats_inside_early hα hβ hγ hpositive ht hz.1 hz.2.1 hlt))
  · exact heq

/-- At scales through one half, increasing the outer ratio at fixed inner-to-outer
ratio strictly improves the weighted three-reading design. -/
theorem weighted_outer_early_scale {α β γ t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (ht : t ∈ Ioc 0 (1/2 : ℝ)) :
    let cost := fun p : ℝ × (ℝ × ℝ) => weightedCost α β γ p.1 p.2.1 p.2.2
    (∀ x y : ℝ, 0 < x → x < y → y < 1 → cost (t, (x/y, 1)) < cost (t, (x, y))) ∧
    (∀ z : ℝ × ℝ, z ∈ legalRatios →
      IsMinOn (fun z => cost (t, z)) legalRatios z → z.2 = 1) :=
  weighted_outer_early_scale_of_positive hα hβ.le hγ (Or.inr (Or.inl hβ)) ht

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
