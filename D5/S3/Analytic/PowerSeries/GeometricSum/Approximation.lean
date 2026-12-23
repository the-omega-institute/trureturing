/- GID: D5/S3/Analytic/PowerSeries/GeometricSum/Approximation
   generality: G
   mirror-B: D5/B/S3/Analytic/PowerSeries/GeometricSum/Approximation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Geometric count laws and their uniform signed remainder. -/

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open PowerSeries Finset Set
open scoped PowerSeries BigOperators Interval

namespace D5.S3.Analytic.PowerSeries.GeometricSum.Approximation

noncomputable section


abbrev Series := PowerSeries ℝ

def geom (y : ℝ) : Series := PowerSeries.mk fun n => y ^ n
def geomLaw (y : ℝ) : Series := C (1 - y) * geom y
def countLaw {c : ℕ} (y : Fin c → ℝ) : Series :=
  ∏ j, geomLaw (y j)
def nb (c : ℕ) (w : ℝ) : Series := geomLaw w ^ c
def shiftedNB (c : ℕ) (w : ℝ) : Series := X ^ 2 * nb (c + 2) w
def mean {c : ℕ} (y : Fin c → ℝ) : ℝ := (∑ j, y j) / c
def spread {c : ℕ} (y : Fin c → ℝ) (r : ℕ) : ℝ := ∑ j, |y j - mean y| ^ r
def mass (p : Series) : ℝ := ∑' n, coeff n p
def absolutelySummable (p : Series) : Prop := Summable (fun n => |coeff n p|)
def tv (p q : Series) : ℝ := (∑' n, |coeff n p - coeff n q|) / 2
def correction {c : ℕ} (y : Fin c → ℝ) : Series :=
  C (spread y 2 / (2 * (1 - mean y)^2)) * (shiftedNB c (mean y) - nb c (mean y))
theorem geom_eq_rescale (y : ℝ) :
    geom y = rescale y (PowerSeries.mk (1 : ℕ → ℝ)) := by
  ext n
  simp [geom, coeff_rescale]

private theorem geomLaw_coeff (y : ℝ) (n : ℕ) :
    coeff n (geomLaw y) = (1 - y) * y ^ n := by rw [geomLaw, coeff_C_mul, geom, coeff_mk]
private theorem abs_one : absolutelySummable (1 : Series) := by
  have h : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) := (hasSum_ite_eq 0 1).summable
  simpa [absolutelySummable, coeff_one, apply_ite] using h

private theorem absSummable_mul {p q : Series} (hp : absolutelySummable p) (hq : absolutelySummable q) :
    absolutelySummable (p * q) := by
  simpa [absolutelySummable, coeff_mul, Real.norm_eq_abs] using
    (summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n => coeff n p) (g := fun n => coeff n q)
      (by simpa only [Real.norm_eq_abs, absolutelySummable] using hp)
      (by simpa only [Real.norm_eq_abs, absolutelySummable] using hq))

private theorem mass_mul {p q : Series} (hp : absolutelySummable p) (hq : absolutelySummable q) :
    mass (p * q) = mass p * mass q := by
  simpa [mass, coeff_mul] using
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := fun n => coeff n p) (g := fun n => coeff n q)
      (by simpa only [Real.norm_eq_abs, absolutelySummable] using hp)
      (by simpa only [Real.norm_eq_abs, absolutelySummable] using hq)).symm

private theorem abs_C_mul (k : ℝ) {p : Series} (hp : absolutelySummable p) :
    absolutelySummable (C k * p) := by
  simpa [absolutelySummable, abs_mul] using
    (show Summable (fun n => |coeff n p|) from hp).mul_left |k|
private theorem mass_C_mul (k : ℝ) (p : Series) : mass (C k * p) = k * mass p := by
  simp [mass, tsum_mul_left]
private theorem abs_geom {y : ℝ} (hy : |y| < 1) : absolutelySummable (geom y) := by
  simpa [absolutelySummable, geom, ← pow_abs] using summable_geometric_of_lt_one (abs_nonneg y) hy
private theorem mass_geom {y : ℝ} (hy : |y| < 1) : mass (geom y) = (1 - y)⁻¹ := by
  simpa [mass, geom, Real.norm_eq_abs] using
    (hasSum_geom_series_inverse y (by rwa [Real.norm_eq_abs])).tsum_eq

theorem geomLaw_probability {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    absolutelySummable (geomLaw y) ∧ mass (geomLaw y) = 1 ∧
      ∀ n, 0 ≤ coeff n (geomLaw y) := by
  have ha : |y| < 1 := by rwa [abs_of_nonneg hy]
  refine ⟨abs_C_mul _ (abs_geom ha), ?_, fun n => ?_⟩
  · rw [geomLaw, mass_C_mul, mass_geom ha, mul_inv_cancel₀ (sub_ne_zero.mpr hy'.ne')]
  · rw [geomLaw_coeff]
    positivity

private theorem probability_mul {p q : Series}
    (hp : absolutelySummable p ∧ mass p = 1 ∧ ∀ n, 0 ≤ coeff n p)
    (hq : absolutelySummable q ∧ mass q = 1 ∧ ∀ n, 0 ≤ coeff n q) :
    absolutelySummable (p * q) ∧ mass (p * q) = 1 ∧ ∀ n, 0 ≤ coeff n (p * q) := by
  refine ⟨absSummable_mul hp.1 hq.1, by simp [mass_mul hp.1 hq.1, hp.2.1, hq.2.1], fun n => ?_⟩
  rw [coeff_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hp.2.2 _) (hq.2.2 _)

private theorem probability_one :
    absolutelySummable (1 : Series) ∧ mass (1 : Series) = 1 ∧ ∀ n, 0 ≤ coeff n (1 : Series) := by
  refine ⟨abs_one, ?_, fun n => ?_⟩
  · simp [mass, coeff_one, tsum_ite_eq]
  · by_cases h : n = 0 <;> simp [coeff_one, h]

theorem countLaw_probability {c : ℕ} {y : Fin c → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) :
    absolutelySummable (countLaw y) ∧ mass (countLaw y) = 1 ∧ ∀ n, 0 ≤ coeff n (countLaw y) := by
  unfold countLaw
  induction (univ : Finset (Fin c)) using Finset.induction with
  | empty => simpa using probability_one
  | insert j s hj ih =>
      rw [prod_insert hj]
      exact probability_mul (geomLaw_probability (hy j) (hy' j)) ih

theorem nb_probability (c : ℕ) {w : ℝ} (hw : 0 ≤ w) (hw' : w < 1) :
    absolutelySummable (nb c w) ∧ mass (nb c w) = 1 ∧ ∀ n, 0 ≤ coeff n (nb c w) := by
  induction c with
  | zero => simpa [nb] using probability_one
  | succ c ih => rw [nb, pow_succ, ← nb]; exact probability_mul ih (geomLaw_probability hw hw')

private theorem probability_X_sq :
    absolutelySummable (X ^ 2 : Series) ∧ mass (X ^ 2 : Series) = 1 ∧
      ∀ n, 0 ≤ coeff n (X ^ 2 : Series) := by
  have h : HasSum (fun n : ℕ => if n = 2 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 2 1
  have heq : ∀ n, coeff n (X ^ 2 : Series) = if n = 2 then 1 else 0 := by
    intro n
    simp [coeff_X_pow]
  refine ⟨?_, ?_, fun n => ?_⟩
  · simpa [absolutelySummable, heq, apply_ite] using h.summable
  · simp [mass, heq]
  · rw [heq]; split <;> norm_num

theorem shiftedNB_probability (c : ℕ) {w : ℝ} (hw : 0 ≤ w) (hw' : w < 1) :
    absolutelySummable (shiftedNB c w) ∧ mass (shiftedNB c w) = 1 ∧
      ∀ n, 0 ≤ coeff n (shiftedNB c w) :=
  probability_mul probability_X_sq (nb_probability _ hw hw')

private theorem geom_mul_factor (y : ℝ) : geom y * (1 - C y * X) = 1 := by
  simpa [geom_eq_rescale, rescale_X] using
    congrArg (rescale y) (mk_one_mul_one_sub_eq_one ℝ)

private theorem derivative_geom (y : ℝ) :
    derivative (geom y) = geom y * (C y * geom y) := by
  rw [derivative.leibniz_of_mul_eq_one (geom_mul_factor y)]
  simp [Derivation.leibniz, smul_eq_mul]
  ring

private theorem derivative_ratio (w y : ℝ) :
    derivative (geom y * (1 - C w * X)) =
      (geom y * (1 - C w * X)) * (C y * geom y - C w * geom w) := by
  have h : (geom y * (1 - C w * X)) * (C w * geom w) = geom y * C w := by
    calc
      _ = geom y * C w * (geom w * (1 - C w * X)) := by ring
      _ = _ := by rw [geom_mul_factor, mul_one]
  rw [mul_sub (geom y * (1 - C w * X)), h, Derivation.leibniz]
  simp [Derivation.leibniz, derivative_geom, smul_eq_mul]
  ring

private def ratio {c : ℕ} (w : ℝ) (y : Fin c → ℝ) : Series :=
  ∏ j, geom (y j) * (1 - C w * X)
private def rateCoefficients {c : ℕ} (w : ℝ) (y : Fin c → ℝ) (k : ℕ) : ℝ :=
  (∑ j, (y j)^k - (c : ℝ) * w^k) / k

private theorem derivative_ratio_prod {c : ℕ} (w : ℝ) (y : Fin c → ℝ) :
    derivative (ratio w y) = ratio w y *
      (∑ j, (C (y j) * geom (y j) - C w * geom w)) := by
  unfold ratio
  induction (univ : Finset (Fin c)) using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
      rw [prod_insert hj, sum_insert hj, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        derivative_ratio, ih]
      ring

private theorem coeff_rate_generator {c : ℕ} (w : ℝ) (y : Fin c → ℝ) (n : ℕ) :
    coeff n (∑ j, (C (y j) * geom (y j) - C w * geom w)) =
      rateCoefficients w y (n + 1) * (n + 1) := by
  rw [rateCoefficients, Nat.cast_add_one, div_mul_cancel₀ _ (by positivity)]
  simp [geom, mul_comm, pow_succ, sum_sub_distrib, nsmul_eq_mul]

private theorem ratio_coeff_zero {c : ℕ} (w : ℝ) (y : Fin c → ℝ) :
    coeff 0 (ratio w y) = 1 := by
  rw [coeff_zero_eq_constantCoeff]
  simp [ratio, geom, constantCoeff_mk]

private theorem ratio_cancels {c : ℕ} (w : ℝ) (y : Fin c → ℝ) :
    geom w ^ c * ratio w y = ∏ j, geom (y j) := by
  have hp : (∏ _j : Fin c, geom w) = geom w ^ c := by simp
  rw [ratio, ← hp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  calc
    _ = geom (y j) * (geom w * (1 - C w * X)) := by ring
    _ = _ := by rw [geom_mul_factor, mul_one]

private theorem prob_factor {c : ℕ} (w : ℝ) (y : Fin c → ℝ) :
    (∏ j, C (1 - y j)) * (geom w ^ c * ratio w y) = countLaw y := by
  rw [ratio_cancels, ← prod_mul_distrib]
  rfl

private theorem mean_weight_sum {c : ℕ} (hc : 0 < c) :
    (∑ _j : Fin c, (1 : ℝ) / c) = 1 := by
  simp [div_eq_mul_inv, Nat.cast_ne_zero.mpr hc.ne']

private theorem sum_eq_mean_mul {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) :
    ∑ j, y j = (c : ℝ) * mean y := by
  unfold mean
  field_simp
theorem mean_nonneg {c : ℕ} {y : Fin c → ℝ} (hy : ∀ j, 0 ≤ y j) :
    0 ≤ mean y := div_nonneg (sum_nonneg fun j _ => hy j) (Nat.cast_nonneg _)

private theorem rate_nonneg {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ} (hy : ∀ j, 0 ≤ y j)
    (k : ℕ) : 0 ≤ rateCoefficients (mean y) y k := by
  have H := (convexOn_pow (𝕜 := ℝ) k).map_sum_le
    (t := (univ : Finset (Fin c))) (w := fun _ : Fin c => (1 : ℝ) / c) (p := y)
    (fun _ _ => by positivity) (mean_weight_sum hc) (fun j _ => hy j)
  have heq (z : Fin c → ℝ) : ∑ j, (1 / (c : ℝ)) • z j = mean z := by
    simp [mean, smul_eq_mul, ← mul_sum, div_eq_inv_mul]
  simp_rw [heq, mean] at H
  rw [le_div_iff₀ (Nat.cast_pos.mpr hc), mul_comm] at H
  exact div_nonneg (sub_nonneg.mpr H) (Nat.cast_nonneg _)

private theorem rate_one {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) :
    rateCoefficients (mean y) y 1 = 0 := by
  simp only [rateCoefficients, pow_one, Nat.cast_one, div_one]
  rw [sum_eq_mean_mul hc, sub_self]

private theorem ratio_coeff_lower {c : ℕ} (w : ℝ) (y : Fin c → ℝ)
    (ha : ∀ k, 0 ≤ rateCoefficients w y k) :
    ∀ n, 0 ≤ coeff n (ratio w y) ∧
      (0 < n → rateCoefficients w y n ≤ coeff n (ratio w y)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [ratio_coeff_zero]
      | succ n =>
          have he := congrArg (coeff n) (derivative_ratio_prod w y)
          rw [coeff_derivative, coeff_mul] at he
          simp_rw [coeff_rate_generator] at he
          have hmem : (0, n) ∈ Finset.antidiagonal n := by simp
          have hle := Finset.single_le_sum
            (f := fun p : ℕ × ℕ => coeff p.1 (ratio w y) *
              (rateCoefficients w y (p.2 + 1) * ((p.2 : ℝ) + 1))) (s := Finset.antidiagonal n)
            (fun p hp => by
              apply mul_nonneg (ih _ ?_).1 (mul_nonneg (ha _) (by positivity))
              have h := Finset.mem_antidiagonal.mp hp
              omega) hmem
          rw [ratio_coeff_zero, one_mul, ← he] at hle
          have h := le_of_mul_le_mul_right hle (by positivity : (0 : ℝ) < n + 1)
          exact ⟨(ha _).trans h, fun _ => h⟩

theorem summable_coeff {p : Series} (hp : absolutelySummable p) :
    Summable (fun n => coeff n p) := by
  exact (show Summable (fun n => ‖coeff n p‖) by simpa [Real.norm_eq_abs, absolutelySummable] using hp).of_norm

theorem abs_sub {p q : Series} (hp : absolutelySummable p)
    (hq : absolutelySummable q) : absolutelySummable (p - q) := by
  have hp' : Summable (fun n => |coeff n p|) := hp
  have hq' : Summable (fun n => |coeff n q|) := hq
  exact (hp'.add hq').of_nonneg_of_le (fun n => abs_nonneg _) fun n => by
    simpa only [map_sub, sub_zero, zero_sub, abs_neg] using abs_sub_le (coeff n p) 0 (coeff n q)

private theorem abs_add {p q : Series} (hp : absolutelySummable p)
    (hq : absolutelySummable q) : absolutelySummable (p + q) := by
  have hp' : Summable (fun n => |coeff n p|) := hp
  have hq' : Summable (fun n => |coeff n q|) := hq
  exact (hp'.add hq').of_nonneg_of_le (fun n => abs_nonneg _) fun n => by
    simpa only [map_add] using abs_add_le (coeff n p) (coeff n q)

private theorem mass_sub {p q : Series} (hp : absolutelySummable p) (hq : absolutelySummable q) :
    mass (p - q) = mass p - mass q := by
  simp only [mass, map_sub, (summable_coeff hp).tsum_sub (summable_coeff hq)]

private theorem mass_add {p q : Series} (hp : absolutelySummable p) (hq : absolutelySummable q) :
    mass (p + q) = mass p + mass q := by
  simp only [mass, map_add, (summable_coeff hp).tsum_add (summable_coeff hq)]

private theorem abs_X : absolutelySummable (X : Series) := by
  simpa [absolutelySummable, coeff_X, apply_ite] using
    (hasSum_ite_eq (1 : ℕ) (1 : ℝ)).summable
private theorem mass_X : mass (X : Series) = 1 := by simp [mass, coeff_X, tsum_ite_eq]

private theorem ratio_mass {c : ℕ} {w : ℝ} {y : Fin c → ℝ}
    (hy : ∀ j, |y j| < 1) :
    absolutelySummable (ratio w y) ∧ mass (ratio w y) = ∏ j, (1 - w) / (1 - y j) := by
  have hf : absolutelySummable (1 - C w * X) := abs_sub abs_one (abs_C_mul w abs_X)
  have hmf : mass (1 - C w * X) = 1 - w := by
    rw [mass_sub abs_one (abs_C_mul w abs_X), probability_one.2.1, mass_C_mul, mass_X, mul_one]
  unfold ratio
  induction (univ : Finset (Fin c)) using Finset.induction with
  | empty => simp [abs_one, probability_one.2.1]
  | insert j s hj ih =>
      have hag := abs_geom (hy j)
      have h := absSummable_mul hag hf
      rw [prod_insert hj, prod_insert hj]
      refine ⟨absSummable_mul h ih.1, ?_⟩
      rw [mass_mul h ih.1, mass_mul hag hf, mass_geom (hy j), hmf, ih.2, div_eq_mul_inv, mul_comm (1 - w)]


private def rateSeries {c : ℕ} (w : ℝ) (y : Fin c → ℝ) : Series :=
  PowerSeries.mk (rateCoefficients w y)

private theorem rate_mass {c : ℕ} {w : ℝ} (y : Fin c → ℝ)
    (hw : |w| < 1) (hy : ∀ j, |y j| < 1) :
    HasSum (fun n => coeff n (rateSeries w y))
      ((∑ j, -Real.log (1 - y j)) - c * -Real.log (1 - w)) := by
  have hs : HasSum (fun n : ℕ => ∑ j, y j ^ (n + 1) / (n + 1))
      (∑ j, -Real.log (1 - y j)) :=
    hasSum_sum fun j _ => Real.hasSum_pow_div_log_of_abs_lt_one (hy j)
  have ht := hs.sub ((Real.hasSum_pow_div_log_of_abs_lt_one hw).mul_left (c : ℝ))
  have heq (n : ℕ) : (∑ j, y j ^ (n + 1) / ((n : ℝ) + 1)) -
      (c : ℝ) * (w ^ (n + 1) / ((n : ℝ) + 1)) = coeff (n + 1) (rateSeries w y) := by
    simp only [rateSeries, coeff_mk, rateCoefficients, Nat.cast_add_one, sum_div, sub_div, mul_div_assoc]
  have hh : HasSum (fun n : ℕ => coeff (n + 1) (rateSeries w y))
      ((∑ j, -Real.log (1 - y j)) - c * -Real.log (1 - w)) := by simpa only [heq] using ht
  apply (hasSum_nat_add_iff' 1).mp
  simpa [sum_range_one, rateSeries, rateCoefficients] using hh

private theorem exp_rate_mass {c : ℕ} {w : ℝ} {y : Fin c → ℝ}
    (hw : 0 ≤ w) (hw' : w < 1) (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) :
    Real.exp (mass (rateSeries w y)) = mass (ratio w y) := by
  have hwabs : |w| < 1 := by rwa [abs_of_nonneg hw]
  have hyabs (j : Fin c) : |y j| < 1 := by rw [abs_of_nonneg (hy j)]; exact hy' j
  rw [mass, (rate_mass y hwabs hyabs).tsum_eq, Real.exp_sub, Real.exp_sum, (ratio_mass hyabs).2]
  simp_rw [Real.exp_neg, Real.exp_log (sub_pos.mpr (hy' _))]
  rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hw'), div_inv_eq_mul]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]

private theorem rate_abs {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hw : |mean y| < 1) (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, |y j| < 1) :
    absolutelySummable (rateSeries (mean y) y) := by
  unfold absolutelySummable
  simp_rw [rateSeries, coeff_mk, abs_of_nonneg (rate_nonneg hc hy _)]
  simpa only [rateSeries, coeff_mk] using (rate_mass y hw hy').summable

private theorem tv_le_mul {p q : Series} (hp : absolutelySummable p) (hq : absolutelySummable q) :
    tv (p * q) 0 ≤ ((∑' n, |coeff n p|) * ∑' n, |coeff n q|) / 2 := by
  unfold tv
  simp only [map_zero, sub_zero]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hp' : Summable (fun n => |coeff n p|) := hp
  have hq' : Summable (fun n => |coeff n q|) := hq
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => |coeff n p|) (g := fun n => |coeff n q|)
    (by simpa using hp') (by simpa using hq')]
  apply Summable.tsum_le_tsum _ (absSummable_mul hp hq)
    (summable_sum_mul_antidiagonal_of_summable_mul
      (Summable.mul_of_nonneg hp' hq' (fun _ => abs_nonneg _) fun _ => abs_nonneg _))
  intro n
  rw [coeff_mul]
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
    (fun ij : ℕ × ℕ => coeff ij.1 p * coeff ij.2 q) (Finset.antidiagonal n)
private theorem tv_eq_sub (p q : Series) : tv p q = tv (p - q) 0 := by
  simp [tv, map_sub]

private theorem tv_contract {p q r : Series} (hp : absolutelySummable p)
    (hp0 : ∀ n, 0 ≤ coeff n p) (hp1 : mass p = 1)
    (hq : absolutelySummable q) (hr : absolutelySummable r) :
    tv (p * q) (p * r) ≤ tv q r := by
  rw [tv_eq_sub (p * q), ← mul_sub]
  convert tv_le_mul hp (abs_sub hq hr) using 1
  simp only [abs_of_nonneg (hp0 _)]
  rw [← mass, hp1, one_mul, tv_eq_sub q]
  simp [tv]

theorem tv_triangle {p q r : Series} (hp : absolutelySummable p)
    (hq : absolutelySummable q) (hr : absolutelySummable r) : tv p r ≤ tv p q + tv q r := by
  have hs (a b : Series) (ha : absolutelySummable a) (hb : absolutelySummable b) :
      Summable (fun n => |coeff n a - coeff n b|) := by
    simpa only [absolutelySummable, map_sub] using abs_sub ha hb
  unfold tv
  rw [← add_div, ← (hs p q hp hq).tsum_add (hs q r hq hr)]
  exact div_le_div_of_nonneg_right
    (Summable.tsum_le_tsum (fun n => abs_sub_le _ _ _) (hs p r hp hr)
      ((hs p q hp hq).add (hs q r hq hr))) (by norm_num)
theorem tv_symm (p q : Series) : tv p q = tv q p := by
  simp only [tv, abs_sub_comm]

private theorem tv_probability_le_one {p q : Series}
    (hp : absolutelySummable p) (hq : absolutelySummable q)
    (hp0 : ∀ n, 0 ≤ coeff n p) (hq0 : ∀ n, 0 ≤ coeff n q)
    (hp1 : mass p = 1) (hq1 : mass q = 1) :
    tv p q ≤ 1 := by
  have h := @tv_triangle p 0 q hp (by simp [absolutelySummable]) hq
  rw [tv_symm 0 q] at h
  simp only [tv, map_zero, sub_zero, abs_of_nonneg (hp0 _), abs_of_nonneg (hq0 _)] at h
  change tv p q ≤ mass p / 2 + mass q / 2 at h
  linarith


private theorem coeff_rate_zero {c : ℕ} (w : ℝ) (y : Fin c → ℝ) :
    coeff 0 (rateSeries w y) = 0 := by simp [rateSeries, rateCoefficients]

private theorem ratio_residue_nonneg {c : ℕ} (w : ℝ) (y : Fin c → ℝ)
    (ha : ∀ k, 0 ≤ rateCoefficients w y k) :
    ∀ n, 0 ≤ coeff n (ratio w y - 1 - rateSeries w y) := by
  intro n
  by_cases hn : n = 0
  · subst n; simp only [map_sub, coeff_zero_one, coeff_rate_zero, ratio_coeff_zero, sub_self, le_refl]
  · simpa [coeff_one, hn, rateSeries, sub_nonneg] using
      (ratio_coeff_lower w y ha n).2 (Nat.pos_of_ne_zero hn)

private theorem tv_zero (p : Series) (hp : ∀ n, 0 ≤ coeff n p) :
    tv p 0 = mass p / 2 := by simp [tv, mass, abs_of_nonneg (hp _)]

private theorem tv_sub_bound {p q : Series} (hp : absolutelySummable p)
    (hq : absolutelySummable q) (hp0 : ∀ n, 0 ≤ coeff n p) (hq0 : ∀ n, 0 ≤ coeff n q) :
    tv (p - q) 0 ≤ (mass p + mass q) / 2 := by
  rw [← tv_eq_sub]
  have h := tv_triangle hp (by simp [absolutelySummable] : absolutelySummable 0) hq
  rw [tv_symm 0 q, tv_zero p hp0, tv_zero q hq0, ← add_div] at h
  exact h

private theorem rate_truncation {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hw : 0 ≤ mean y) (hw' : mean y < 1) (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) :
    let U := ratio (mean y) y
    let R := rateSeries (mean y) y
    let rate := mass R
    let a := Real.exp (-rate)
    let J := C a * U
    absolutelySummable J ∧ mass J = 1 ∧
       tv J 1 ≤ rate ∧ tv J (C (1 - rate) + R) ≤ rate^2 := by
  dsimp only
  set U := ratio (mean y) y
  set R := rateSeries (mean y) y
  set rate := mass R
  set a := Real.exp (-rate)
  let J := C a * U
  have hyabs (j : Fin c) : |y j| < 1 := by rw [abs_of_nonneg (hy j)]; exact hy' j
  have hU := (ratio_mass (w := mean y) hyabs).1
  have hwabs : |mean y| < 1 := by rwa [abs_of_nonneg hw]
  have hR := rate_abs hc hwabs hy hyabs
  have hR0 (n : ℕ) : 0 ≤ coeff n R := by
    simpa only [R, rateSeries, coeff_mk] using rate_nonneg hc hy n
  have hrate : 0 ≤ rate := tsum_nonneg hR0
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hrate)
  have hre := Real.one_sub_le_exp_neg rate
  have h1a : 1 - a ≤ rate := by change 1 - rate ≤ a at hre; linarith
  have hJ : absolutelySummable J := abs_C_mul _ hU
  have hJmass : mass J = 1 := by
    dsimp only [J]
    rw [mass_C_mul, ← exp_rate_mass hw hw' hy hy']
    change Real.exp (-rate) * Real.exp rate = 1
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
  have hJzero : coeff 0 J = a := by simp only [J, U, coeff_C_mul, ratio_coeff_zero, mul_one]
  have hP1 : mass (1 : Series) = 1 := probability_one.2.1
  refine ⟨hJ, hJmass, ?_, ?_⟩
  · let F := J - C a
    have hCa : absolutelySummable (C a) := by simpa only [mul_one] using abs_C_mul a abs_one
    have hF : absolutelySummable F := abs_sub hJ hCa
    have hF0 (n : ℕ) : 0 ≤ coeff n F := by
      by_cases hn : n = 0
      · subst n; rw [show F = J - C a by rfl, map_sub, hJzero, coeff_zero_C, sub_self]
      · simpa only [F, map_sub, coeff_C, hn, ite_false, sub_zero, J, coeff_C_mul] using
          mul_nonneg ha (ratio_coeff_lower _ _ (rate_nonneg hc hy) n).1
    have hFm : mass F = 1 - a := by
      dsimp only [F]
      rw [mass_sub hJ hCa, hJmass, ← mul_one (C a), mass_C_mul, hP1, mul_one]
    have hC : absolutelySummable (C (1-a)) := by simpa only [mul_one] using abs_C_mul (1-a) abs_one
    have hC0 (n : ℕ) : 0 ≤ coeff n (C (1-a) : Series) := by
      rw [coeff_C]; split <;> linarith
    have heq : J - 1 = F - C (1-a) := by dsimp only [F]; rw [map_sub, map_one]; ring
    rw [tv_eq_sub, heq]
    apply (tv_sub_bound hF hC hF0 hC0).trans
    rw [hFm, ← mul_one (C (1-a)), mass_C_mul, hP1, mul_one]
    linarith
  · let E := U - 1 - R
    have hE := abs_sub (abs_sub hU abs_one) hR
    have hE0 := ratio_residue_nonneg _ _ (rate_nonneg hc hy)
    have hEcoeff (n : ℕ) : 0 ≤ coeff n E := hE0 n
    let F := C (a - 1 + rate) + C a * E
    let G := C (1-a) * R
    have hF : absolutelySummable F := abs_add
      (by simpa only [mul_one] using abs_C_mul (a - 1 + rate) abs_one) (abs_C_mul _ hE)
    have hG : absolutelySummable G := abs_C_mul _ hR
    have hf (n : ℕ) : 0 ≤ coeff n F := by
      simp only [F, map_add, coeff_C, coeff_C_mul]
      refine add_nonneg ?_ (mul_nonneg ha (hEcoeff n))
      split <;> linarith
    have hg (n : ℕ) : 0 ≤ coeff n G := by
      simpa only [G, coeff_C_mul] using mul_nonneg (sub_nonneg.mpr ha1) (hR0 n)
    have hGm : mass G = (1-a)*rate := mass_C_mul _ _
    have hF_eq : F = J - C (1-rate) - C a * R := by
      simp only [F, E, J, map_add, map_sub, map_one]
      ring
    have htemp : absolutelySummable (J - C (1-rate)) :=
      abs_sub hJ (by simpa only [mul_one] using abs_C_mul (1-rate) abs_one)
    have hFm : mass F = (1-a)*rate := by
      rw [hF_eq, mass_sub htemp (abs_C_mul _ hR),
        mass_sub hJ (by simpa only [mul_one] using abs_C_mul (1-rate) abs_one), hJmass,
        ← mul_one (C (1-rate)), mass_C_mul, hP1, mul_one, mass_C_mul]
      change 1 - (1 - rate) - a * rate = _
      ring
    have heq : J - (C (1-rate) + R) = F - G := by
      dsimp only [G]
      rw [hF_eq]
      simp only [map_sub, map_one]
      ring
    rw [tv_eq_sub, heq]
    apply (tv_sub_bound hF hG hf hg).trans
    rw [hFm, hGm, ← two_mul, mul_comm (2 : ℝ), mul_div_cancel_right₀ _ (by norm_num), pow_two]
    exact mul_le_mul_of_nonneg_right h1a hrate


private theorem finite_factorization {c : ℕ} {w : ℝ} {y : Fin c → ℝ}
    (hw : 0 ≤ w) (hw' : w < 1) (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) :
    countLaw y = nb c w * (C (Real.exp (-mass (rateSeries w y))) * ratio w y) := by
  have yabs (j : Fin c) : |y j| < 1 := by rw [abs_of_nonneg (hy j)]; exact hy' j
  have d : 1 - w ≠ 0 := (sub_pos.mpr hw').ne'
  have hprod : (∏ j, (C (1 - y j) : Series)) = C (∏ j, (1 - y j)) := by rw [map_prod]
  have hscale : (1 - w)^c * Real.exp (-mass (rateSeries w y)) = ∏ j, (1 - y j) := by
    rw [Real.exp_neg, exp_rate_mass hw hw' hy hy', (ratio_mass yabs).2, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_div]
    field_simp
  calc
    countLaw y = C (∏ j, (1 - y j)) * (geom w ^ c * ratio w y) := by rw [← hprod, prob_factor]
    _ = _ := by
      rw [nb, geomLaw, mul_pow, ← map_pow, ← hscale, map_mul]
      ring

private theorem ordinary_le_rate {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hw : 0 ≤ mean y) (hw' : mean y < 1) (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) :
    tv (countLaw y) (nb c (mean y)) ≤ mass (rateSeries (mean y) y) := by
  have hg := rate_truncation hc hw hw' hy hy'
  have hp := nb_probability c hw hw'
  rw [finite_factorization hw hw' hy hy']
  conv_lhs => arg 2; rw [← mul_one (nb c (mean y))]
  exact (tv_contract hp.1 hp.2.2 hp.2.1 hg.1 abs_one).trans hg.2.2.1


private theorem cd_powDiv (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ => x ^ k / (k : ℝ)) := by fun_prop

private theorem deriv_powDiv (k n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun u : ℝ => u ^ k / (k : ℝ)) x =
      ((k.descFactorial n : ℝ) * x ^ (k - n)) / k := by
  rw [iteratedDeriv_div_const, iteratedDeriv_pow]

private theorem deriv1 (k : ℕ) (hk : 0 < k) (x : ℝ) :
    iteratedDeriv 1 (fun u : ℝ => u ^ k / (k : ℝ)) x = x ^ (k-1) := by
  rw [deriv_powDiv, Nat.descFactorial_one]
  field_simp

private theorem deriv2 (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    iteratedDeriv 2 (fun u : ℝ => u ^ k / (k : ℝ)) x = ((k : ℝ)-1)*x^(k-2) := by
  rw [deriv_powDiv, show (2 : ℕ) = 1+1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one,
    Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  field_simp

private theorem deriv3 (k : ℕ) (hk : 3 ≤ k) (x : ℝ) :
    iteratedDeriv 3 (fun u : ℝ => u ^ k / (k : ℝ)) x = ((k : ℝ)-1)*((k : ℝ)-2)*x^(k-3) := by
  rw [deriv_powDiv, show (3 : ℕ) = 2+1 by rfl, Nat.descFactorial_succ,
    show (2 : ℕ) = 1+1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
  simp only [Nat.cast_mul, Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_sub (show 1 ≤ k by omega),
    Nat.cast_one, Nat.cast_ofNat]
  field_simp

private theorem tay1 {w x : ℝ} (hne : w ≠ x) {k : ℕ} (hk : 0 < k) :
    taylorWithinEval (fun u : ℝ => u ^ k / (k : ℝ)) 1 (uIcc w x) w x =
      w^k/k + w^(k-1)*(x-w) := by
  have h := iteratedDerivWithin_eq_iteratedDeriv (n := 1) (uniqueDiffOn_uIcc hne)
    ((cd_powDiv k 1).contDiffAt (x := w)) left_mem_uIcc
  rw [show (1 : ℕ) = 0+1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  norm_num only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
    pow_one, one_mul, smul_eq_mul]
  rw [h, deriv1 k hk]
  ring

private theorem tay2 {w x : ℝ} (hne : w ≠ x) {k : ℕ} (hk : 2 ≤ k) :
    taylorWithinEval (fun u : ℝ => u ^ k / (k : ℝ)) 2 (uIcc w x) w x =
      w^k/k + w^(k-1)*(x-w) + ((k : ℝ)-1)*w^(k-2)*(x-w)^2/2 := by
  have h := iteratedDerivWithin_eq_iteratedDeriv (n := 2) (uniqueDiffOn_uIcc hne)
    ((cd_powDiv k 2).contDiffAt (x := w)) left_mem_uIcc
  rw [show (2 : ℕ) = 1+1 by rfl, taylorWithinEval_succ, tay1 hne (by omega)]
  norm_num only [Nat.cast_one, one_add_one_eq_two, Nat.factorial_one, mul_one, smul_eq_mul]
  rw [h, deriv2 k hk]
  ring

private theorem center_bounds {x w m ξ : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hxm : x ≤ m)
    (hwm : w ≤ m) (hξ : ξ ∈ uIoo w x) : 0 ≤ ξ ∧ ξ ≤ m := by
  exact ⟨(le_min hw hx).trans hξ.1.le, hξ.2.le.trans (max_le hwm hxm)⟩

private theorem powDiv_second {x w m : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hxm : x ≤ m)
    (hwm : w ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    |x ^ k / (k : ℝ) - (w^k/k + w^(k-1)*(x-w))| ≤
      |x-w|^2 * (((k : ℝ)-1) * m^(k-2)) / 2 := by
  by_cases hne : w = x
  · subst x; simp
  obtain ⟨ξ, hξ, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) hne (cd_powDiv k 2).contDiffOn
  rw [tay1 hne (by omega), deriv2 k hk] at he
  have ⟨hξ0, hξm⟩ := center_bounds hx hw hxm hwm hξ
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))
  rw [he, abs_div, abs_mul, abs_of_nonneg (mul_nonneg hk1 (pow_nonneg hξ0 _)), ← pow_abs]
  norm_num only [Nat.reduceAdd, Nat.factorial, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_one, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = |x-w|^2 * (((k : ℝ)-1) * ξ^(k-2)) / 2 := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ0 hξm _) hk1

private theorem powDiv_third {x w m : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hxm : x ≤ m)
    (hwm : w ≤ m) {k : ℕ} (hk : 3 ≤ k) :
    |x ^ k / (k : ℝ) - (w^k/k + w^(k-1)*(x-w) + ((k : ℝ)-1)*w^(k-2)*(x-w)^2/2)| ≤
      |x-w|^3 * (((k : ℝ)-1) * ((k : ℝ)-2) * m^(k-3)) / 6 := by
  by_cases hne : w = x
  · subst x; simp
  obtain ⟨ξ, hξ, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2) hne (cd_powDiv k 3).contDiffOn
  rw [tay2 hne (by omega), deriv3 k hk] at he
  have ⟨hξ0, hξm⟩ := center_bounds hx hw hxm hwm hξ
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))
  have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by exact sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ k by omega))
  rw [he, abs_div, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hk1 hk2) (pow_nonneg hξ0 _)), ← pow_abs]
  norm_num only [Nat.reduceAdd, Nat.factorial, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_one, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  calc
    _ = |x-w|^3 * (((k : ℝ)-1) * ((k : ℝ)-2) * ξ^(k-3)) / 6 := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ0 hξm _) (mul_nonneg hk1 hk2)

open scoped BigOperators
open Set

private theorem sum_centered {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) :
    ∑ j, (y j - mean y) = 0 := by
  rw [Finset.sum_sub_distrib]
  simp [sum_eq_mean_mul hc y, nsmul_eq_mul]

private theorem rate_second {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hy : ∀ j, 0 ≤ y j) {M : ℝ} (hM : ∀ j, y j ≤ M) (hwM : mean y ≤ M)
    {k : ℕ} (hk : 2 ≤ k) :
    rateCoefficients (mean y) y k ≤
      (spread y 2 / 2) * (((k : ℝ) - 1) * M^(k-2)) := by
  let w := mean y
  have hsum : rateCoefficients w y k =
      ∑ j, ((y j)^k / (k : ℝ) - (w^k/(k : ℝ) + w^(k-1)*(y j-w))) := by
    rw [rateCoefficients, sub_div, sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, show (∑ j, (y j - w)) = 0 from sum_centered hc y, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  rw [hsum]
  calc
    _ ≤ ∑ j, |y j - w|^2 * (((k : ℝ) - 1) * M^(k-2)) / 2 :=
      Finset.sum_le_sum fun j _ => (le_abs_self _).trans
        (powDiv_second (hy j) (mean_nonneg hy) (hM j) hwM hk)
    _ = _ := by
      simp only [spread, w]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      ring

private theorem rate_third {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hy : ∀ j, 0 ≤ y j) {M : ℝ} (hM : ∀ j, y j ≤ M) (hwM : mean y ≤ M)
    {k : ℕ} (hk : 3 ≤ k) :
    |rateCoefficients (mean y) y k -
      (spread y 2 / 2) * (((k : ℝ)-1)*(mean y)^(k-2))| ≤
      (spread y 3 / 6) * (((k : ℝ)-1)*((k : ℝ)-2)*M^(k-3)) := by
  let w := mean y
  have hsum : rateCoefficients w y k - (spread y 2 / 2) * (((k : ℝ)-1)*w^(k-2)) =
      ∑ j, ((y j)^k / (k : ℝ) -
        (w^k/(k : ℝ) + w^(k-1)*(y j-w) + ((k : ℝ)-1)*w^(k-2)*(y j-w)^2/2)) := by
    rw [rateCoefficients, sub_div, sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      show (∑ j, (y j - w)) = 0 from sum_centered hc y, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
    simp only [spread, sq_abs, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, |y j - w|^3 * (((k : ℝ)-1)*((k : ℝ)-2)*M^(k-3)) / 6 :=
      Finset.sum_le_sum fun j _ => powDiv_third (hy j) (mean_nonneg hy) (hM j) hwM hk
    _ = _ := by
      simp only [spread, w]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      ring

private theorem rate_two {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) :
    rateCoefficients (mean y) y 2 = spread y 2 / 2 := by
  have h (j : Fin c) :
      |y j - mean y|^2 = (y j)^2 - (mean y)^2 - 2*mean y*(y j-mean y) := by
    rw [sq_abs]
    ring
  simp only [rateCoefficients, Nat.cast_ofNat, spread, h, sum_sub_distrib, ← mul_sum,
    sum_centered hc y, mul_zero, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem geom_sq_coeff (w : ℝ) (n : ℕ) :
    coeff n (geom w ^ 2) = ((n : ℝ)+1) * w^n := by
  rw [geom_eq_rescale, ← map_pow, show (2 : ℕ) = 1+1 by rfl,
    mk_one_pow_eq_mk_choose_add, coeff_rescale, coeff_mk]
  simp [Nat.choose_one_right, add_comm, mul_comm]

private theorem series_shift_coeff {p : Series} (n : ℕ) :
    coeff (n+2) ((X : Series)^2 * p) = coeff n p := by rw [mul_comm, coeff_mul_X_pow]

private def quadraticSeries {c : ℕ} (y : Fin c → ℝ) : Series :=
  C (spread y 2 / 2) * (X^2 * geom (mean y)^2)

private theorem quad_coeff_add_two {c : ℕ} (y : Fin c → ℝ) (n : ℕ) :
    coeff (n+2) (quadraticSeries y) = (spread y 2 / 2) * (((n : ℝ)+1)*(mean y)^n) := by
  rw [quadraticSeries, coeff_C_mul, series_shift_coeff, geom_sq_coeff]

private theorem quad_coeff_zero_one {c : ℕ} (y : Fin c → ℝ) {n : ℕ} (hn : n < 2) :
    coeff n (quadraticSeries y) = 0 := by
  rw [quadraticSeries, coeff_C_mul, mul_comm (X^2), coeff_mul_X_pow', ite_eq_right (by omega), mul_zero]

private theorem quad_abs {c : ℕ} (y : Fin c → ℝ) (hw : |mean y| < 1) :
    absolutelySummable (quadraticSeries y) := by
  have hg := abs_geom hw
  have hgg : absolutelySummable (geom (mean y)^2) := by rw [pow_two]; exact absSummable_mul hg hg
  unfold quadraticSeries
  exact abs_C_mul _ (absSummable_mul probability_X_sq.1 hgg)

private theorem quad_mass {c : ℕ} (y : Fin c → ℝ) (hw : |mean y| < 1) :
    mass (quadraticSeries y) = spread y 2 / (2 * (1 - mean y)^2) := by
  have hg := abs_geom hw
  have hgg : absolutelySummable (geom (mean y)^2) := by rw [pow_two]; exact absSummable_mul hg hg
  rw [quadraticSeries, mass_C_mul, mass_mul probability_X_sq.1 hgg,
    probability_X_sq.2.1, one_mul, pow_two, mass_mul hg hg, mass_geom hw]
  have hd : 1 - mean y ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hw).2.ne'
  field_simp

theorem mean_le {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ} {M : ℝ}
    (hM : ∀ j, y j ≤ M) : mean y ≤ M := by
  rw [mean, div_le_iff₀ (Nat.cast_pos.mpr hc), mul_comm M]
  simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := (univ : Finset (Fin c))) fun j _ => hM j)

def maximum {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) : ℝ :=
  (Finset.univ.image y).max' (by
    let j : Fin c := ⟨0,hc⟩
    exact ⟨y j, mem_image_of_mem _ (Finset.mem_univ j)⟩)

theorem max_attained {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) :
    ∃ j, y j = maximum hc y := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem _ _ : maximum hc y ∈ Finset.univ.image y)
  exact ⟨j, hj⟩

theorem le_maximum {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) (j : Fin c) :
    y j ≤ maximum hc y :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem y (Finset.mem_univ j))

private theorem shifted_mass_eq {p : Series} (hp : absolutelySummable p) (k : ℕ)
    (hzero : ∀ n < k, coeff n p = 0) :
    (∑' n, coeff (n+k) p) = mass p := by
  have hs := (hasSum_nat_add_iff' k).mpr (summable_coeff hp).hasSum
  simpa only [Finset.sum_eq_zero (fun n hn => hzero n (Finset.mem_range.mp hn)), sub_zero, mass]
    using hs.tsum_eq

private theorem rate_bound {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) (hw' : mean y < 1)
    {M : ℝ} (hM : ∀ j, y j ≤ M) (hM0 : 0 ≤ M) (hM1 : M < 1) :
    mass (rateSeries (mean y) y) ≤ spread y 2 / (2 * (1-M)^2) := by
  have hyabs (j : Fin c) : |y j| < 1 := by rw [abs_of_nonneg (hy j)]; exact hy' j
  have hwabs : |mean y| < 1 := by rwa [abs_of_nonneg (mean_nonneg hy)]
  have hMabs : ‖M‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hM0]
  have hR := rate_abs hc hwabs hy hyabs
  have hmajor := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hMabs).mul_left (spread y 2 / 2)
  rw [← shifted_mass_eq hR 2 (fun n hn => by
    interval_cases n
    · exact coeff_rate_zero _ _
    · simpa only [rateSeries, coeff_mk] using rate_one hc y)]
  refine (Summable.tsum_le_tsum ?_ ((summable_nat_add_iff 2).mpr (summable_coeff hR)) hmajor.summable).trans_eq ?_
  · intro n
    simpa [rateSeries, Nat.choose_one_right, add_comm (1 : ℕ) n, add_sub_cancel_right (n:ℝ) (1:ℝ), show (n:ℝ) + 2 - 1 = n + 1 by ring] using
      rate_second hc hy hM (mean_le hc hM) (k := n+2) (by omega)
  · rw [hmajor.tsum_eq]
    norm_num
    have hd : 1 - M ≠ 0 := sub_ne_zero.mpr hM1.ne'
    field_simp

private theorem quad_error {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) (hw' : mean y < 1)
    {M : ℝ} (hM : ∀ j, y j ≤ M) (hM0 : 0 ≤ M) (hM1 : M < 1) :
    (∑' n, |coeff n (rateSeries (mean y) y) - coeff n (quadraticSeries y)|) ≤
      spread y 3 / (3 * (1-M)^3) := by
  have hyabs (j : Fin c) : |y j| < 1 := by rw [abs_of_nonneg (hy j)]; exact hy' j
  have hwabs : |mean y| < 1 := by rwa [abs_of_nonneg (mean_nonneg hy)]
  have hMabs : ‖M‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hM0]
  have hR := rate_abs hc hwabs hy hyabs
  have hdiff : Summable (fun n => |coeff n (rateSeries (mean y) y) - coeff n (quadraticSeries y)|) := by
    simpa only [absolutelySummable, map_sub] using abs_sub hR (quad_abs y hwabs)
  have hmajor := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hMabs).mul_left (spread y 3 / 3)
  have hchoose (n : ℕ) : ((n+2).choose 2 : ℝ) = ((n:ℝ)+2)*((n:ℝ)+1)/2 := by
    rw [Nat.choose_two_right, Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_pred_self (n+2))) (by norm_num)]
    push_cast
    rfl
  have hzero : ∀ n < 3, |coeff n (rateSeries (mean y) y) - coeff n (quadraticSeries y)| = 0 := by
    intro n hn
    interval_cases n
    · rw [coeff_rate_zero, quad_coeff_zero_one y (by decide), sub_self, abs_zero]
    · rw [rateSeries, coeff_mk, rate_one hc y, quad_coeff_zero_one y (by decide), sub_self, abs_zero]
    · rw [show (2:ℕ) = 0+2 by rfl, quad_coeff_add_two, rateSeries, coeff_mk]
      simp [rate_two hc y]
  have hs := (hasSum_nat_add_iff' 3).mpr hdiff.hasSum
  rw [Finset.sum_eq_zero (fun n hn => hzero n (Finset.mem_range.mp hn)), sub_zero] at hs
  rw [← hs.tsum_eq]
  refine (Summable.tsum_le_tsum ?_ hs.summable hmajor.summable).trans_eq ?_
  · intro n
    rw [show n+3 = (n+1)+2 by omega, quad_coeff_add_two, rateSeries, coeff_mk]
    rw [hchoose]
    have h := rate_third hc hy hM (mean_le hc hM) (k := n+3) (by omega)
    simp only [Nat.cast_add, Nat.cast_ofNat,
      show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega] at h
    convert h using 1 <;> push_cast <;> ring
  · rw [hmajor.tsum_eq]
    norm_num
    have hd : 1 - M ≠ 0 := sub_ne_zero.mpr hM1.ne'
    field_simp
private theorem abs_C (a : ℝ) : absolutelySummable (C a : Series) := by
  simpa only [mul_one] using abs_C_mul a abs_one
private theorem tv_C (a : ℝ) : tv (C a : Series) 0 = |a| / 2 := by
  simp [tv, coeff_C, apply_ite, tsum_ite_eq]

private theorem mass_centering {p q : Series} (hp : absolutelySummable p) (hq : absolutelySummable q) :
    tv (C (1-mass p) + p) (C (1-mass q) + q) ≤
      ∑' n, |coeff n p - coeff n q| := by
  let r := p - q
  have hr := abs_sub hp hq
  have heq : (C (1 - mass p) + p) - (C (1 - mass q) + q) = r - C (mass r) := by
    dsimp only [r]
    rw [mass_sub hp hq, map_sub, map_sub, map_sub]
    ring
  rw [tv_eq_sub, heq, ← tv_eq_sub]
  have h := tv_triangle hr (by simp [absolutelySummable] : absolutelySummable (0 : Series))
    (abs_C (mass r))
  rw [tv_symm 0 (C (mass r)), tv_C] at h
  have hm : |mass r| ≤ ∑' n, |coeff n r| := by
    simpa [mass, Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun n => coeff n r) (by simpa only [absolutelySummable, Real.norm_eq_abs, r] using hr)
  have final := (show tv r (C (mass r)) ≤ _ from h).trans
    (add_le_add (le_refl _) (div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 2)))
  simp only [tv, map_zero, sub_zero, r, map_sub] at final ⊢
  linarith

private theorem corrected_factorization {c : ℕ} {y : Fin c → ℝ}
    (hw : |mean y| < 1) :
    nb c (mean y) + correction y =
      nb c (mean y) * (C (1 - mass (quadraticSeries y)) + quadraticSeries y) := by
  have d : 1 - mean y ≠ 0 := by have := (abs_lt.mp hw).2; linarith
  rw [quad_mass y hw, correction, quadraticSeries, shiftedNB]
  have hscale : spread y 2 / (2 * (1 - mean y)^2) * (1 - mean y)^2 = spread y 2 / 2 := by
    field_simp
  have hmain :
      C (spread y 2 / (2 * (1 - mean y)^2)) * nb 2 (mean y) =
        C (spread y 2 / 2) * geom (mean y)^2 := by
    rw [nb, geomLaw, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, hscale]
  have hpow : nb (c+2) (mean y) = nb c (mean y) * nb 2 (mean y) := pow_add _ _ _
  rw [hpow]
  simp only [map_sub, map_one, mul_sub, mul_add]
  calc
    _ = nb c (mean y) + X^2 * nb c (mean y) *
        (C (spread y 2 / (2 * (1 - mean y)^2)) * nb 2 (mean y)) -
        C (spread y 2 / (2 * (1 - mean y)^2)) * nb c (mean y) := by ring
    _ = _ := by rw [hmain]; ring
def sharperBound {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) : ℝ :=
  spread y 3 / (3 * (1 - maximum hc y)^3) + spread y 2 ^ 2 / (4 * (1 - maximum hc y)^4)
private theorem correction_abs {c : ℕ} {y : Fin c → ℝ}
    (hw : 0 ≤ mean y) (hw' : mean y < 1) : absolutelySummable (correction y) :=
  abs_C_mul _ (abs_sub (shiftedNB_probability c hw hw').1 (nb_probability c hw hw').1)

theorem corrected_mass {c : ℕ} {y : Fin c → ℝ}
    (hw : 0 ≤ mean y) (hw' : mean y < 1) :
    absolutelySummable (nb c (mean y) + correction y) ∧ mass (correction y) = 0 ∧
      mass (nb c (mean y) + correction y) = 1 := by
  have hp := nb_probability c hw hw'
  have ht := shiftedNB_probability c hw hw'
  have ha := correction_abs hw hw'
  have hm : mass (correction y) = 0 := by
    rw [correction, mass_C_mul, mass_sub ht.1 hp.1, ht.2.1, hp.2.1, sub_self, mul_zero]
  exact ⟨abs_add hp.1 ha, hm, by rw [mass_add hp.1 ha, hp.2.1, hm, add_zero]⟩

private theorem corrected_sharp {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) :
    tv (countLaw y) (nb c (mean y) + correction y) ≤ sharperBound hc y := by
  have ⟨j, hj⟩ := max_attained hc y
  have hM0 : 0 ≤ maximum hc y := hj ▸ hy j
  have hM1 : maximum hc y < 1 := hj ▸ hy' j
  have hw := mean_nonneg hy
  have hw' := (mean_le hc (le_maximum hc y)).trans_lt hM1
  have hwabs : |mean y| < 1 := by rwa [abs_of_nonneg hw]
  have hyabs (j : Fin c) : |y j| < 1 := by rw [abs_of_nonneg (hy j)]; exact hy' j
  have hp := nb_probability c hw hw'
  have hg := rate_truncation hc hw hw' hy hy'
  have hR := rate_abs hc hwabs hy hyabs
  have hB := quad_abs y hwabs
  have hL := rate_bound hc hy hy' hw' (le_maximum hc y) hM0 hM1
  have hR0 : 0 ≤ mass (rateSeries (mean y) y) := by
    apply tsum_nonneg
    intro n
    simpa only [rateSeries, coeff_mk] using rate_nonneg hc hy n
  rw [finite_factorization hw hw' hy hy', corrected_factorization hwabs]
  refine (tv_contract hp.1 hp.2.2 hp.2.1 hg.1 (abs_add (abs_C _) hB)).trans ?_
  refine (tv_triangle hg.1 (abs_add (abs_C (1 - mass (rateSeries (mean y) y))) hR) (abs_add (abs_C _) hB)).trans ?_
  refine (add_le_add hg.2.2.2 ((mass_centering hR hB).trans
    (quad_error hc hy hy' hw' (le_maximum hc y) hM0 hM1))).trans ?_
  unfold sharperBound
  have hsquare := pow_le_pow_left₀ hR0 hL 2
  have hnormalize : (spread y 2 / (2 * (1 - maximum hc y)^2)) ^ 2 =
      spread y 2 ^ 2 / (4 * (1 - maximum hc y)^4) := by
    have hd : 1 - maximum hc y ≠ 0 := sub_ne_zero.mpr hM1.ne'
    field_simp
    ring
  rw [hnormalize] at hsquare
  linarith

private theorem tv_scale (a : ℝ) (p : Series) :
    tv (C a * p) 0 = |a| * tv p 0 := by
  simp [tv, coeff_C_mul, abs_mul, tsum_mul_left, mul_div_assoc]

theorem correction_tv {c : ℕ} {y : Fin c → ℝ} :
    tv (nb c (mean y) + correction y) (nb c (mean y)) =
      (spread y 2 / (2 * (1 - mean y)^2)) *
        tv (shiftedNB c (mean y)) (nb c (mean y)) := by
  rw [tv_eq_sub, add_sub_cancel_left, correction, tv_scale, abs_of_nonneg (by
    unfold spread
    positivity), ← tv_eq_sub]

private theorem ordinary_uniform {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) :
    tv (countLaw y) (nb c (mean y)) ≤ 4 * spread y 2 / (1 - mean y)^2 := by
  have hw := mean_nonneg hy
  have ⟨j, hj⟩ := max_attained hc y
  have hM1 : maximum hc y < 1 := hj ▸ hy' j
  have hw' := (mean_le hc (le_maximum hc y)).trans_lt hM1
  have hd : 0 < 1 - mean y := sub_pos.mpr hw'
  by_cases hM : maximum hc y ≤ mean y + (1 - mean y) / 2
  · have hL := rate_bound hc hy hy' hw' (fun j => (le_maximum hc y j).trans hM)
      (by linarith) (by linarith)
    refine (ordinary_le_rate hc hw hw' hy hy').trans (hL.trans ?_)
    have heq : 1 - (mean y + (1 - mean y) / 2) = (1 - mean y) / 2 := by ring
    rw [heq, show spread y 2 / (2 * ((1-mean y)/2)^2) =
      2 * spread y 2 / (1-mean y)^2 by field_simp]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have : 0 ≤ spread y 2 := Finset.sum_nonneg fun j _ => by positivity
    linarith
  · have hq := countLaw_probability hy hy'
    have hp := nb_probability c hw hw'
    refine (tv_probability_le_one hq.1 hp.1 hq.2.2 hp.2.2 hq.2.1 hp.2.1).trans ?_
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    have hsmall : (1-mean y)/2 < y j - mean y := by
      have := lt_of_not_ge hM
      rw [← hj] at this
      linarith
    have hbig := Finset.single_le_sum (f := fun j => |y j - mean y|^2)
      (fun _ _ => by positivity) (mem_univ j)
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (1 - mean y)/2) hsmall.le 2
    rw [abs_of_nonneg (by linarith : 0 ≤ y j - mean y)] at hbig
    change (y j - mean y)^2 ≤ spread y 2 at hbig
    nlinarith

theorem corrected_bounds {c : ℕ} (hc : 0 < c) {y : Fin c → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, y j < 1) :
    tv (countLaw y) (nb c (mean y) + correction y) ≤
      min ((9 / (2 * (1 - mean y)^2)) * spread y 2) (sharperBound hc y) := by
  refine le_min ?_ (corrected_sharp hc hy hy')
  have hw := mean_nonneg hy
  have ⟨j, hj⟩ := max_attained hc y
  have hw' : mean y < 1 := (mean_le hc (le_maximum hc y)).trans_lt (hj ▸ hy' j)
  have hq := countLaw_probability hy hy'
  have hp := nb_probability c hw hw'
  have ht := shiftedNB_probability c hw hw'
  have hTP := tv_probability_le_one ht.1 hp.1 ht.2.2 hp.2.2 ht.2.1 hp.2.1
  have ha := corrected_mass (y := y) hw hw'
  refine (tv_triangle hq.1 hp.1 ha.1).trans ?_
  rw [tv_symm (nb c (mean y)), correction_tv]
  have hs : 0 ≤ spread y 2 / (2 * (1 - mean y)^2) := by unfold spread; positivity
  have hscale := mul_le_mul_of_nonneg_left hTP hs
  have hsum := add_le_add (ordinary_uniform hc hy hy') hscale
  refine hsum.trans_eq ?_
  have hd : 1 - mean y ≠ 0 := sub_ne_zero.mpr hw'.ne'
  field_simp
  ring

end

end D5.S3.Analytic.PowerSeries.GeometricSum.Approximation
