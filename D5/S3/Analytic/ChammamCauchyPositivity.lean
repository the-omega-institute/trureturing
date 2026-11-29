/- GID: D5/S3/Analytic/ChammamCauchyPositivity
   generality: G
   mirror-B: D5/B/S3/Analytic/ChammamCauchyPositivity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Attainment of the low-moment positivity bounds for real Cauchy powers. -/

module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Operations
public import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Attainment of the Cauchy positivity bounds -/

public section

namespace D5.S3.Analytic.ChammamCauchyPositivity

noncomputable section

open scoped BigOperators
open Polynomial (X C)

/-- Real polynomial functionals with zeroth moment one. -/
abbrev Functional := {w : Polynomial ℝ →ₗ[ℝ] ℝ // w 1 = 1}

instance functionalCoeFun : CoeFun Functional (fun _ => Polynomial ℝ → ℝ) := ⟨fun w => w.val⟩

/-- The raw moment of order `n`. -/
def moment (w : Functional) (n : ℕ) : ℝ := w (X ^ n)

@[simp] private theorem apply_one (w : Functional) : w 1 = 1 := w.property

@[simp] private theorem moment_zero (w : Functional) : moment w 0 = 1 := by
  simp [moment]

/-- The ordinary formal moment series, with the raw moments as coefficients. -/
def series (w : Functional) : PowerSeries ℝ := PowerSeries.mk (moment w)

@[simp] private theorem coeff_series (w : Functional) (n : ℕ) :
    PowerSeries.coeff n (series w) = moment w n := PowerSeries.coeff_mk _ _

@[simp] private theorem constant_series (w : Functional) :
    (series w).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_series, moment_zero]

private theorem ext_moment {u v : Functional} (h : ∀ n, moment u n = moment v n) :
    u = v := by
  apply Subtype.ext
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simpa [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow, moment] using h n

/-- Evaluation at a real point. -/
def dirac (c : ℝ) : Functional := by
  let L : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := Polynomial.eval c
      map_add' := fun p q => by simp
      map_smul' := fun a p => by simp [Polynomial.smul_eq_C_mul] }
  exact ⟨L, by simp [L]⟩

@[simp] private theorem dirac_apply (c : ℝ) (p : Polynomial ℝ) :
    dirac c p = p.eval c := rfl

@[simp] private theorem dirac_moment (c : ℝ) (n : ℕ) : moment (dirac c) n = c ^ n := by
  simp [moment]

private def ofSeries (f : PowerSeries ℝ) (hf : f.constantCoeff = 1) : Functional := by
  let L := (Polynomial.basisMonomials ℝ).constr ℝ (fun n => PowerSeries.coeff n f)
  refine ⟨L, ?_⟩
  have h := (Polynomial.basisMonomials ℝ).constr_basis ℝ
    (fun n => PowerSeries.coeff n f) 0
  simpa [L, Polynomial.coe_basisMonomials, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    using h

@[simp] private theorem moment_ofSeries (f : PowerSeries ℝ) (hf : f.constantCoeff = 1)
    (n : ℕ) : moment (ofSeries f hf) n = PowerSeries.coeff n f := by
  simpa [moment, ofSeries, Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
    using (Polynomial.basisMonomials ℝ).constr_basis ℝ (fun n => PowerSeries.coeff n f) n

@[simp] private theorem series_ofSeries (f : PowerSeries ℝ) (hf : f.constantCoeff = 1) :
    series (ofSeries f hf) = f := by
  ext n
  simp

private theorem series_injective : Function.Injective series := by
  intro u v h
  exact ext_moment fun n => by simpa using congrArg (PowerSeries.coeff n) h

private theorem constant_log (w : Functional) :
    (PowerSeries.logOf (series w)).constantCoeff = 0 :=
  PowerSeries.constantCoeff_logOf (constant_series w)

private theorem log_exp_subst (f : PowerSeries ℝ) (hf : f.constantCoeff = 0) :
    PowerSeries.logOf ((PowerSeries.exp ℝ).subst f) = f := by
  have h := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  have hs : ((PowerSeries.exp ℝ - 1).subst f : PowerSeries ℝ) =
      (PowerSeries.exp ℝ).subst f - 1 := by
    rw [PowerSeries.subst_sub h]
    rw [← PowerSeries.coe_substAlgHom h (R := ℝ), map_one]
  rw [PowerSeries.logOf_eq, ← hs, ← PowerSeries.subst_comp_subst_apply
    PowerSeries.HasSubst.exp_sub_one h, PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X h]

private theorem exp_subst_log (f : PowerSeries ℝ) (hf : f.constantCoeff = 1) :
    (PowerSeries.exp ℝ).subst (PowerSeries.logOf f) = f := by
  have hz : (f - 1).constantCoeff = 0 := by simp [hf]
  have h := PowerSeries.HasSubst.of_constantCoeff_zero' hz
  rw [PowerSeries.logOf_eq, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log h,
    PowerSeries.subst_exp_log, PowerSeries.subst_add h, PowerSeries.subst_X h,
    ← PowerSeries.coe_substAlgHom h (R := ℝ), map_one, add_sub_cancel]

private theorem constant_scaled_log (w : Functional) (s : ℝ) :
    (s • PowerSeries.logOf (series w)).constantCoeff = 0 := by
  rw [PowerSeries.constantCoeff_smul, constant_log, smul_zero]

/-- Arbitrary real Cauchy powers, by formal substitution in the exponential series. -/
def cauchyPower (w : Functional) (s : ℝ) : Functional :=
  ofSeries ((PowerSeries.exp ℝ).subst (s • PowerSeries.logOf (series w))) (by
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constant_scaled_log w s),
      PowerSeries.constantCoeff_exp, map_one])

/-- The power series of a real Cauchy power is the substituted formal exponential. -/
theorem series_cauchyPower (w : Functional) (s : ℝ) :
    series (cauchyPower w s) = (PowerSeries.exp ℝ).subst (s • PowerSeries.logOf (series w)) :=
  series_ofSeries _ _

private theorem cauchyPower_one (w : Functional) : cauchyPower w 1 = w := by
  apply series_injective
  rw [series_cauchyPower, one_smul, exp_subst_log _ (constant_series w)]

private theorem cauchyPower_zero (w : Functional) : cauchyPower w 0 = dirac 0 := by
  apply series_injective
  rw [series_cauchyPower, zero_smul, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp, map_one]
  ext n
  cases n <;> simp

/-- Iteration of real Cauchy powers multiplies the exponents. -/
theorem cauchyPower_mul (w : Functional) (s t : ℝ) :
    cauchyPower (cauchyPower w s) t = cauchyPower w (s * t) := by
  apply series_injective
  rw [series_cauchyPower, series_cauchyPower, series_cauchyPower,
    log_exp_subst _ (constant_scaled_log w s), smul_smul, mul_comm t s]

private theorem coeff_subst_sum (f g : PowerSeries ℝ) (hg : g.constantCoeff = 0)
    (n : ℕ) : PowerSeries.coeff n (f.subst g) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j f * PowerSeries.coeff n (g ^ j) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra hout
  have hnj : n < j := by simpa [Finset.mem_range, not_lt] using hout
  have hz := PowerSeries.coeff_of_lt_order n
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hnj)
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero j hg))
  exact hj (by dsimp only; rw [hz, mul_zero])

private theorem moment_power_sum (w : Functional) (s : ℝ) (n : ℕ) :
    moment (cauchyPower w s) n =
      ∑ j ∈ Finset.range (n + 1), (PowerSeries.coeff j (PowerSeries.exp ℝ) *
        PowerSeries.coeff n (PowerSeries.logOf (series w) ^ j)) * s ^ j := by
  rw [← coeff_series, series_cauchyPower, coeff_subst_sum _ _ (constant_scaled_log w s)]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_pow, PowerSeries.coeff_smul, smul_eq_mul]
  ring

/-- Each moment of a real Cauchy power is polynomial, hence continuous, in its exponent. -/
theorem continuous_moment_power (w : Functional) (n : ℕ) :
    Continuous (fun s : ℝ => moment (cauchyPower w s) n) := by
  simp only [moment_power_sum]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_id.pow j)

private theorem continuous_power_apply (w : Functional) (p : Polynomial ℝ) :
    Continuous (fun s : ℝ => cauchyPower w s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun s : ℝ => cauchyPower w s (p + q)) =
        (fun s => cauchyPower w s p) + (fun s => cauchyPower w s q) by
      funext s
      exact map_add (cauchyPower w s).val p q]
    exact hp.add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    rw [show (fun s : ℝ => cauchyPower w s (a • X ^ n)) =
        (fun _ => a) * (fun s => moment (cauchyPower w s) n) by
      funext s
      exact map_smul (cauchyPower w s).val a (X ^ n)]
    exact continuous_const.mul (continuous_moment_power w n)

/-- Positivity on all squares, including squares on which the functional is zero. -/
def Positive (w : Functional) : Prop := ∀ p : Polynomial ℝ, 0 ≤ w (p ^ 2)

/-- The nonnegative, real exponents at which the Cauchy powers are positive. -/
def Ip (w : Functional) : Set ℝ := {s | 0 ≤ s ∧ Positive (cauchyPower w s)}

/-- The supremum of the nonnegative real positive exponents, allowing an infinite index. -/
def J (w : Functional) : EReal := sSup ((fun s : ℝ => (s : EReal)) '' Ip w)

private theorem dirac_positive (c : ℝ) : Positive (dirac c) := by
  intro p
  simpa using sq_nonneg (p.eval c)

private theorem zero_mem_Ip (w : Functional) : 0 ∈ Ip w :=
  ⟨le_rfl, cauchyPower_zero w ▸ dirac_positive 0⟩

private theorem Ip_closed (w : Functional) : IsClosed (Ip w) := by
  have h : Ip w = Set.Ici 0 ∩ ⋂ p : Polynomial ℝ, {s : ℝ | 0 ≤ cauchyPower w s (p ^ 2)} := by
    ext s
    simp [Ip, Positive]
  rw [h]
  exact isClosed_Ici.inter (isClosed_iInter fun p =>
    isClosed_le continuous_const (continuous_power_apply w (p ^ 2)))

/-- Every real least upper bound of the feasible exponents is itself feasible. -/
theorem mem_Ip_of_isLUB (w : Functional) {s : ℝ} (hs : IsLUB (Ip w) s) :
    s ∈ Ip w :=
  hs.mem_of_isClosed ⟨0, zero_mem_Ip w⟩ (Ip_closed w)


private theorem index_le_iff {w : Functional} {r : ℝ} :
    J w ≤ (r : EReal) ↔ r ∈ upperBounds (Ip w) := by
  simp [J, sSup_le_iff, upperBounds, EReal.coe_le_coe_iff]

private theorem le_index {w : Functional} {r : ℝ} (hr : r ∈ Ip w) :
    (r : EReal) ≤ J w :=
  le_sSup ⟨r, hr, rfl⟩

private theorem mem_Ip_of_index_eq {w : Functional} {r : ℝ} (hr : J w = (r : EReal)) :
    r ∈ Ip w := by
  apply mem_Ip_of_isLUB w
  exact ⟨index_le_iff.mp hr.le, fun _ hs =>
    EReal.coe_le_coe_iff.mp (hr ▸ index_le_iff.mpr hs)⟩

/-- The printed bound in the nonzero-mean branch. -/
def bound1 (w : Functional) : ℝ := 2 * moment w 2 / moment w 1 ^ 2 - 1

/-- The printed bound in the zero-mean, positive second moment branch. -/
def bound2 (w : Functional) : ℝ :=
  2 * moment w 4 / moment w 2 ^ 2 - 1 - 2 * moment w 3 ^ 2 / moment w 2 ^ 3

private theorem coeff_sq_two (f : PowerSeries ℝ) (h₀ : f.constantCoeff = 0) :
    PowerSeries.coeff 2 (f ^ 2) = PowerSeries.coeff 1 f ^ 2 := by
  have hz : PowerSeries.coeff 0 f = 0 := by simpa using h₀
  rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, hz, pow_two]

private theorem coeff_pow_vanish (f : PowerSeries ℝ) {d n j : ℕ}
    (hd : (d : ℕ∞) ≤ f.order) (hn : n < j * d) :
    PowerSeries.coeff n (f ^ j) = 0 := by
  apply PowerSeries.coeff_of_lt_order n
  calc
    (n : ℕ∞) < ((j * d : ℕ) : ℕ∞) := by exact_mod_cast hn
    _ = j • (d : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ j • f.order := nsmul_le_nsmul_right hd j
    _ ≤ (f ^ j).order := PowerSeries.le_order_pow f j

private theorem moment_power_one (w : Functional) (s : ℝ) :
    moment (cauchyPower w s) 1 = s * moment w 1 := by
  have formula (t : ℝ) : moment (cauchyPower w t) 1 =
      t * PowerSeries.coeff 1 (PowerSeries.logOf (series w)) := by
    rw [moment_power_sum]
    norm_num [Finset.sum_range_succ, PowerSeries.coeff_exp, mul_comm]
  have h := formula 1
  rw [cauchyPower_one, one_mul] at h
  rw [formula, ← h]

private theorem moment_power_two (w : Functional) (s : ℝ) :
    moment (cauchyPower w s) 2 =
      s * moment w 2 + (s ^ 2 - s) * moment w 1 ^ 2 / 2 := by
  let f := PowerSeries.logOf (series w)
  have h₁ : PowerSeries.coeff 1 f = moment w 1 := by
    have h := moment_power_sum w 1 1
    norm_num [Finset.sum_range_succ, PowerSeries.coeff_exp, cauchyPower_one] at h
    exact h.symm
  have formula (t : ℝ) : moment (cauchyPower w t) 2 =
      t * PowerSeries.coeff 2 f + t ^ 2 * moment w 1 ^ 2 / 2 := by
    rw [moment_power_sum]
    change (∑ j ∈ Finset.range 3, (PowerSeries.coeff j (PowerSeries.exp ℝ) *
      PowerSeries.coeff 2 (f ^ j)) * t ^ j) = _
    have hsq := coeff_sq_two f (constant_log w)
    norm_num [Finset.sum_range_succ, PowerSeries.coeff_exp, hsq, h₁]
    ring
  have h₂ := formula 1
  simp only [cauchyPower_one, one_mul, one_pow] at h₂
  rw [formula, show PowerSeries.coeff 2 f = moment w 2 - moment w 1 ^ 2 / 2 by linarith]
  ring

private theorem moment_power_centered (w : Functional) (s : ℝ) (hw : moment w 1 = 0) :
    moment (cauchyPower w s) 3 = s * moment w 3 ∧
    moment (cauchyPower w s) 4 =
      s * moment w 4 + (s ^ 2 - s) * moment w 2 ^ 2 / 2 := by
  let f := PowerSeries.logOf (series w)
  have h₀ : PowerSeries.coeff 0 f = 0 := by simpa using constant_log w
  have h₁ : PowerSeries.coeff 1 f = 0 := by
    have h := moment_power_sum w 1 1
    norm_num [Finset.sum_range_succ, PowerSeries.coeff_exp, cauchyPower_one, hw] at h
    exact h.symm
  have ho : (2 : ℕ∞) ≤ f.order := by
    apply PowerSeries.nat_le_order_iff.mpr
    intro n hn
    interval_cases n <;> assumption
  have h₂ : PowerSeries.coeff 2 f = moment w 2 := by
    have h := moment_power_sum w 1 2
    change moment (cauchyPower w 1) 2 =
      ∑ j ∈ Finset.range 3, (PowerSeries.coeff j (PowerSeries.exp ℝ) *
        PowerSeries.coeff 2 (f ^ j)) * (1 : ℝ) ^ j at h
    norm_num [Finset.sum_range_succ, PowerSeries.coeff_exp, cauchyPower_one,
      coeff_pow_vanish f ho (by decide : 2 < 2 * 2)] at h
    exact h.symm
  have hsq : PowerSeries.coeff 4 (f ^ 2) = moment w 2 ^ 2 := by
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, h₀, h₁, h₂, pow_two]
  have third (t : ℝ) : moment (cauchyPower w t) 3 = t * PowerSeries.coeff 3 f := by
    rw [moment_power_sum]
    change (∑ j ∈ Finset.range 4, (PowerSeries.coeff j (PowerSeries.exp ℝ) *
      PowerSeries.coeff 3 (f ^ j)) * t ^ j) = _
    norm_num [Finset.sum_range_succ, PowerSeries.coeff_exp,
      coeff_pow_vanish f ho (by decide : 3 < 2 * 2),
      coeff_pow_vanish f ho (by decide : 3 < 3 * 2)]
    ring
  have fourth (t : ℝ) : moment (cauchyPower w t) 4 =
      t * PowerSeries.coeff 4 f + t ^ 2 * moment w 2 ^ 2 / 2 := by
    rw [moment_power_sum]
    change (∑ j ∈ Finset.range 5, (PowerSeries.coeff j (PowerSeries.exp ℝ) *
      PowerSeries.coeff 4 (f ^ j)) * t ^ j) = _
    norm_num [Finset.sum_range_succ, PowerSeries.coeff_exp, hsq,
      coeff_pow_vanish f ho (by decide : 4 < 3 * 2),
      coeff_pow_vanish f ho (by decide : 4 < 4 * 2)]
    ring
  have h₃ := third 1
  have h₄ := fourth 1
  simp only [cauchyPower_one, one_mul, one_pow] at h₃ h₄
  constructor
  · rw [third, ← h₃]
  · rw [fourth, show PowerSeries.coeff 4 f = moment w 4 - moment w 2 ^ 2 / 2 by linarith]
    ring

private theorem map_C_mul (w : Functional) (a : ℝ) (p : Polynomial ℝ) :
    w (C a * p) = a * w p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem map_C (w : Functional) (a : ℝ) : w (C a) = a := by
  simpa using map_C_mul w a 1

private theorem square_zero_mul (w : Functional) (hw : Positive w)
    (q : Polynomial ℝ) (hq : w (q ^ 2) = 0) (p : Polynomial ℝ) : w (p * q) = 0 := by
  by_contra h
  let s := -(w (p ^ 2) + 1) / (2 * w (p * q))
  have hnonneg := hw (p + C s * q)
  rw [show (p + C s * q) ^ 2 =
    p ^ 2 + C (2 * s) * (p * q) + C (s ^ 2) * q ^ 2 by
      simp only [map_mul, map_pow, map_ofNat]
      ring] at hnonneg
  change 0 ≤ w.val (_ + _ + _) at hnonneg
  rw [map_add, map_add] at hnonneg
  change 0 ≤ w (p ^ 2) + w (C (2 * s) * (p * q)) + w (C (s ^ 2) * q ^ 2) at hnonneg
  rw [map_C_mul, map_C_mul, hq, mul_zero, add_zero] at hnonneg
  have hs : (2 * s) * w (p * q) = -(w (p ^ 2) + 1) := by
    dsimp [s]
    field_simp
  linarith

private theorem linear_square (w : Functional) (c : ℝ) :
    w ((X - C c) ^ 2) = moment w 2 - 2 * c * moment w 1 + c ^ 2 := by
  rw [show (X - C c : Polynomial ℝ) ^ 2 =
    X ^ 2 - C (2 * c) * X + C (c ^ 2) by
      simp only [map_mul, map_pow, map_ofNat]
      ring]
  rw [map_add, map_sub]
  change moment w 2 - w (C (2 * c) * X) + w (C (c ^ 2)) = _
  rw [map_C_mul, map_C]
  simp [moment]

private theorem quadratic_square (w : Functional) (a b : ℝ) :
    w ((X ^ 2 - C a * X - C b) ^ 2) =
      moment w 4 - 2 * a * moment w 3 + (a ^ 2 - 2 * b) * moment w 2 +
        (2 * a * b) * moment w 1 + b ^ 2 := by
  rw [show (X ^ 2 - C a * X - C b : Polynomial ℝ) ^ 2 =
    X ^ 4 - C (2 * a) * X ^ 3 + C (a ^ 2 - 2 * b) * X ^ 2 +
      C (2 * a * b) * X + C (b ^ 2) by
        simp only [map_mul, map_pow, map_sub, map_ofNat]
        ring]
  rw [map_add, map_add, map_add, map_sub]
  change moment w 4 - w (C (2 * a) * X ^ 3) + w (C (a ^ 2 - 2 * b) * X ^ 2) +
    w (C (2 * a * b) * X) + w (C (b ^ 2)) = _
  rw [map_C_mul, map_C_mul, map_C_mul, map_C]
  simp [moment]

private theorem bound1_certificate (w : Functional) (s : ℝ) (hw : moment w 1 ≠ 0) :
    cauchyPower w s ((X - C (s * moment w 1)) ^ 2) =
      s * moment w 1 ^ 2 / 2 * (bound1 w - s) := by
  rw [linear_square, moment_power_one, moment_power_two, bound1]
  field_simp
  ring

private theorem bound2_certificate (w : Functional) (s : ℝ)
    (h₁ : moment w 1 = 0) (h₂ : moment w 2 ≠ 0) :
    cauchyPower w s ((X ^ 2 - C (moment w 3 / moment w 2) * X - C (s * moment w 2)) ^ 2) =
      s * moment w 2 ^ 2 / 2 * (bound2 w - s) := by
  obtain ⟨h₃, h₄⟩ := moment_power_centered w s h₁
  rw [quadratic_square, moment_power_one, moment_power_two, h₃, h₄, h₁, bound2]
  field_simp
  ring

private theorem le_bound_of_certificate {w : Functional} {s B : ℝ}
    (hs : s ∈ Ip w) (hs' : 0 < s) {m : ℝ} (hm : m ≠ 0)
    (q : Polynomial ℝ) (hq : cauchyPower w s (q ^ 2) = s * m ^ 2 / 2 * (B - s)) :
    s ≤ B := by
  have h := hs.2 q
  rw [hq] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity : 0 < s * m ^ 2 / 2))

private theorem le_bound1 {w : Functional} {s : ℝ}
    (hw : moment w 1 ≠ 0) (hs : s ∈ Ip w) (hs' : 0 < s) : s ≤ bound1 w :=
  le_bound_of_certificate hs hs' hw _ (bound1_certificate w s hw)

private theorem le_bound2 {w : Functional} {s : ℝ}
    (h₁ : moment w 1 = 0) (h₂ : 0 < moment w 2) (hs : s ∈ Ip w) (hs' : 0 < s) :
    s ≤ bound2 w :=
  le_bound_of_certificate hs hs' h₂.ne' _ (bound2_certificate w s h₁ h₂.ne')


private theorem index_eq_of_mem_of_pos_bound {w : Functional} {B : ℝ} (hB : 0 < B)
    (hmem : B ∈ Ip w) (hbound : ∀ s ∈ Ip w, 0 < s → s ≤ B) : J w = (B : EReal) := by
  refine le_antisymm (index_le_iff.mpr ?_) (le_index hmem)
  intro s hs
  by_cases h : 0 < s
  · exact hbound s hs h
  · linarith

private theorem index_le_max_of_pos_bound {w : Functional} {B : ℝ}
    (hbound : ∀ s ∈ Ip w, 0 < s → s ≤ B) : J w ≤ (↑(max 0 B) : EReal) := by
  apply index_le_iff.mpr
  intro s hs
  by_cases h : 0 < s
  · exact (hbound s hs h).trans (le_max_right _ _)
  · exact (le_of_not_gt h).trans (le_max_left _ _)

private theorem Ip_eq_zero (w : Functional) (h : ∀ s ∈ Ip w, ¬ 0 < s) :
    Ip w = {0} := by
  apply Set.Subset.antisymm
  · intro s hs
    exact le_antisymm (le_of_not_gt (h s hs)) hs.1
  · simpa using zero_mem_Ip w

private theorem index_eq_zero {w : Functional} (h : Ip w = {0}) : J w = 0 := by
  simp [J, h]

private theorem linear_recurrence {w : Functional} {c : ℝ}
    (h : ∀ p : Polynomial ℝ, w (p * (X - C c)) = 0) (n : ℕ) :
    moment w (n + 1) = c * moment w n := by
  have hz := h (X ^ n)
  rw [mul_sub, ← pow_succ, mul_comm (X ^ n) (C c)] at hz
  change w.val (_ - _) = 0 at hz
  rw [map_sub] at hz
  change moment w (n + 1) - w (C c * X ^ n) = 0 at hz
  rw [map_C_mul] at hz
  exact sub_eq_zero.mp hz

private theorem eq_dirac_of_recurrence {w : Functional} {c : ℝ}
    (h : ∀ p : Polynomial ℝ, w (p * (X - C c)) = 0) : w = dirac c := by
  apply ext_moment
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [linear_recurrence h, ih, dirac_moment, dirac_moment, pow_succ, mul_comm]

private theorem quadratic_recurrence {w : Functional} {a b : ℝ}
    (h : ∀ p : Polynomial ℝ, w (p * (X ^ 2 - C a * X - C b)) = 0) (n : ℕ) :
    moment w (n + 2) = a * moment w (n + 1) + b * moment w n := by
  have hz := h (X ^ n)
  rw [show (X : Polynomial ℝ) ^ n * (X ^ 2 - C a * X - C b) =
    X ^ (n + 2) - C a * X ^ (n + 1) - C b * X ^ n by
      rw [pow_add, pow_succ]
      ring] at hz
  change w.val (_ - _ - _) = 0 at hz
  rw [map_sub, map_sub] at hz
  change moment w (n + 2) - w (C a * X ^ (n + 1)) - w (C b * X ^ n) = 0 at hz
  rw [map_C_mul, map_C_mul] at hz
  change moment w (n + 2) - a * moment w (n + 1) - b * moment w n = 0 at hz
  linarith

private def rootPlus (a b : ℝ) : ℝ := (a + Real.sqrt (a ^ 2 + 4 * b)) / 2
private def rootMinus (a b : ℝ) : ℝ := (a - Real.sqrt (a ^ 2 + 4 * b)) / 2

private theorem roots (a : ℝ) {b : ℝ} (hb : 0 < b) :
    rootMinus a b < 0 ∧ 0 < rootPlus a b ∧
    rootMinus a b ^ 2 - a * rootMinus a b - b = 0 ∧
    rootPlus a b ^ 2 - a * rootPlus a b - b = 0 := by
  have hd : 0 < a ^ 2 + 4 * b := by positivity
  have hs := Real.sq_sqrt hd.le
  have hp := Real.sqrt_nonneg (a ^ 2 + 4 * b)
  have h₁ : a < Real.sqrt (a ^ 2 + 4 * b) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a + Real.sqrt (a ^ 2 + 4 * b) by linarith)]
  have h₂ : -a < Real.sqrt (a ^ 2 + 4 * b) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ -a + Real.sqrt (a ^ 2 + 4 * b) by linarith)]
  unfold rootMinus rootPlus
  exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

private def weightPlus (a b : ℝ) : ℝ := -rootMinus a b / (rootPlus a b - rootMinus a b)
private def weightMinus (a b : ℝ) : ℝ := rootPlus a b / (rootPlus a b - rootMinus a b)

private theorem weight_data (a : ℝ) {b : ℝ} (hb : 0 < b) :
    0 < weightPlus a b ∧ 0 < weightMinus a b ∧
    weightPlus a b + weightMinus a b = 1 ∧
    weightPlus a b * rootPlus a b + weightMinus a b * rootMinus a b = 0 := by
  obtain ⟨hm, hp, _, _⟩ := roots a hb
  have hd : 0 < rootPlus a b - rootMinus a b := by linarith
  unfold weightPlus weightMinus
  refine ⟨div_pos (neg_pos.mpr hm) hd, div_pos hp hd, ?_, ?_⟩
  · rw [← add_div, div_eq_iff hd.ne']
    ring
  · field_simp
    ring

/-- The mean-zero, normalized positive functional at the two roots of `X² - aX - b`. -/
def twoPoint (a b : ℝ) (hb : 0 < b) : Functional :=
  ⟨weightPlus a b • (dirac (rootPlus a b)).val +
    weightMinus a b • (dirac (rootMinus a b)).val, by
      change weightPlus a b * dirac (rootPlus a b) 1 +
        weightMinus a b * dirac (rootMinus a b) 1 = 1
      simp only [apply_one, mul_one]
      exact (weight_data a hb).2.2.1⟩

private theorem twoPoint_apply (a b : ℝ) (hb : 0 < b) (p : Polynomial ℝ) :
    twoPoint a b hb p =
      weightPlus a b * p.eval (rootPlus a b) + weightMinus a b * p.eval (rootMinus a b) := rfl

private theorem twoPoint_positive (a b : ℝ) (hb : 0 < b) : Positive (twoPoint a b hb) := by
  obtain ⟨hp, hm, _, _⟩ := weight_data a hb
  intro p
  rw [twoPoint_apply, Polynomial.eval_pow, Polynomial.eval_pow]
  positivity

private theorem twoPoint_first (a b : ℝ) (hb : 0 < b) : moment (twoPoint a b hb) 1 = 0 := by
  simpa [moment, twoPoint_apply] using (weight_data a hb).2.2.2

private theorem twoPoint_recurrence (a b : ℝ) (hb : 0 < b) (n : ℕ) :
    moment (twoPoint a b hb) (n + 2) =
      a * moment (twoPoint a b hb) (n + 1) + b * moment (twoPoint a b hb) n := by
  obtain ⟨_, _, hm, hp⟩ := roots a hb
  apply quadratic_recurrence
  intro p
  rw [twoPoint_apply]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, hm, hp, mul_zero, add_zero]

private theorem eq_twoPoint_of_recurrence {w : Functional} {a b : ℝ} (hb : 0 < b)
    (h₁ : moment w 1 = 0)
    (h : ∀ p : Polynomial ℝ, w (p * (X ^ 2 - C a * X - C b)) = 0) :
    w = twoPoint a b hb := by
  apply ext_moment
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [h₁, twoPoint_first]
  | more n hn hn₁ => rw [quadratic_recurrence h, twoPoint_recurrence, hn, hn₁]

/-- The moment series of the two-point functional is the stated rational series. -/
theorem series_twoPoint (a b : ℝ) (hb : 0 < b) :
    series (twoPoint a b hb) =
      (1 - PowerSeries.C a * PowerSeries.X) *
        (1 - PowerSeries.C a * PowerSeries.X - PowerSeries.C b * PowerSeries.X ^ 2)⁻¹ := by
  let f := series (twoPoint a b hb)
  let d : PowerSeries ℝ := 1 - PowerSeries.C a * PowerSeries.X -
    PowerSeries.C b * PowerSeries.X ^ 2
  have h : f * d = 1 - PowerSeries.C a * PowerSeries.X := by
    ext n
    have shift (c : ℝ) (k : ℕ) : PowerSeries.coeff n (f * (PowerSeries.C c * PowerSeries.X ^ k)) =
        c * (if k ≤ n then PowerSeries.coeff (n - k) f else 0) := by
      rw [← mul_assoc, PowerSeries.coeff_mul_X_pow']
      split <;> simp [PowerSeries.coeff_mul_C, mul_comm]
    simp only [d, mul_sub, mul_one, map_sub]
    have hshift := shift a 1
    rw [pow_one] at hshift
    rw [hshift, shift, PowerSeries.coeff_C_mul]
    change _ = PowerSeries.coeff n (1 : PowerSeries ℝ) - a * PowerSeries.coeff n PowerSeries.X
    obtain _ | _ | n := n
    · simp [f]
    · simp [f, twoPoint_first]
    · have hr := twoPoint_recurrence a b hb n
      simp [f, PowerSeries.coeff_X] at hr ⊢
      linarith
  have hd : d.constantCoeff ≠ 0 := by simp [d]
  calc
    f = (f * d) * d⁻¹ := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ hd, mul_one]
    _ = _ := by rw [h]

private theorem inverse_power (w : Functional) {s : ℝ} (hs : s ≠ 0) :
    cauchyPower (cauchyPower w s) s⁻¹ = w := by
  rw [cauchyPower_mul, mul_inv_cancel₀ hs, cauchyPower_one]

/-- Any positive real power of a nonzero Dirac attains the first bound with unique parameters. -/
theorem dirac_power_parameters (c α : ℝ) (hc : c ≠ 0) (hα : 0 < α) :
    let w := cauchyPower (dirac c) α
    J w = (bound1 w : EReal) ∧ α = (bound1 w)⁻¹ ∧ c = bound1 w * moment w 1 := by
  dsimp only
  let w := cauchyPower (dirac c) α
  have h₁ : moment w 1 = α * c := by
    simp [w, moment_power_one]
  have h₂ : moment w 2 = α * c ^ 2 + (α ^ 2 - α) * c ^ 2 / 2 := by
    simp [w, moment_power_two]
  have hne : moment w 1 ≠ 0 := h₁ ▸ mul_ne_zero hα.ne' hc
  have hB : bound1 w = α⁻¹ := by
    rw [bound1, h₁, h₂]
    field_simp
    ring
  have hm : α⁻¹ ∈ Ip w := ⟨(inv_pos.mpr hα).le, by
    change Positive (cauchyPower (cauchyPower (dirac c) α) α⁻¹)
    rw [inverse_power _ hα.ne']
    exact dirac_positive c⟩
  have hp : 0 < bound1 w := hB ▸ inv_pos.mpr hα
  refine ⟨index_eq_of_mem_of_pos_bound hp (hB ▸ hm) (fun _ hs h => le_bound1 hne hs h), ?_, ?_⟩
  · rw [hB, inv_inv]
  · rw [hB, h₁]
    field_simp

/-- In the nonzero-mean branch, a positive printed bound is attained exactly by Dirac powers. -/
theorem attains_bound1_iff (w : Functional) (hm : moment w 1 ≠ 0) (hB : 0 < bound1 w) :
    J w = (bound1 w : EReal) ↔ ∃ c α : ℝ, c ≠ 0 ∧ 0 < α ∧ w = cauchyPower (dirac c) α := by
  constructor
  · intro h
    let s := bound1 w
    let c := s * moment w 1
    have hp : s ∈ Ip w := mem_Ip_of_index_eq h
    have hq : cauchyPower w s ((X - C c) ^ 2) = 0 := by
      rw [bound1_certificate w s hm]
      simp [s]
    have he := eq_dirac_of_recurrence (fun p => square_zero_mul _ hp.2 _ hq p)
    exact ⟨c, s⁻¹, mul_ne_zero hB.ne' hm, inv_pos.mpr hB, by
      rw [← he, inverse_power _ hB.ne']⟩
  · rintro ⟨c, α, hc, hα, rfl⟩
    exact (dirac_power_parameters c α hc hα).1

/-- Every positive power of a mean-zero two-point functional attains the second bound. -/
theorem twoPoint_power_parameters (a b α : ℝ) (hb : 0 < b) (hα : 0 < α) :
    let w := cauchyPower (twoPoint a b hb) α
    J w = (bound2 w : EReal) ∧ α = (bound2 w)⁻¹ ∧
      a = moment w 3 / moment w 2 ∧ b = bound2 w * moment w 2 ∧
      moment w 1 = 0 ∧ 0 < moment w 2 := by
  dsimp only
  let u := twoPoint a b hb
  let w := cauchyPower u α
  have hu₁ : moment u 1 = 0 := twoPoint_first a b hb
  have hu₂ : moment u 2 = b := by
    simpa [u, twoPoint_first] using twoPoint_recurrence a b hb 0
  have hu₃ : moment u 3 = a * b := by
    simpa [u, hu₁, hu₂] using twoPoint_recurrence a b hb 1
  have hu₄ : moment u 4 = a ^ 2 * b + b ^ 2 := by
    have h := twoPoint_recurrence a b hb 2
    change moment u 4 = a * moment u 3 + b * moment u 2 at h
    rw [h, hu₃, hu₂]
    ring
  have h₁ : moment w 1 = 0 := by simp [w, moment_power_one, hu₁]
  have h₂ : moment w 2 = α * b := by simp [w, moment_power_two, hu₁, hu₂]
  obtain ⟨h₃, h₄⟩ := moment_power_centered u α hu₁
  change moment w 3 = _ at h₃
  change moment w 4 = _ at h₄
  rw [hu₃] at h₃
  rw [hu₄, hu₂] at h₄
  have hpos : 0 < moment w 2 := h₂ ▸ mul_pos hα hb
  have hB : bound2 w = α⁻¹ := by
    rw [bound2, h₂, h₃, h₄]
    field_simp
    ring
  have hm : α⁻¹ ∈ Ip w := ⟨(inv_pos.mpr hα).le, by
    change Positive (cauchyPower (cauchyPower u α) α⁻¹)
    rw [inverse_power _ hα.ne']
    exact twoPoint_positive a b hb⟩
  have hp : 0 < bound2 w := hB ▸ inv_pos.mpr hα
  refine ⟨index_eq_of_mem_of_pos_bound hp (hB ▸ hm)
    (fun _ hs h => le_bound2 h₁ hpos hs h), ?_, ?_, ?_, h₁, hpos⟩
  · rw [hB, inv_inv]
  · rw [h₃, h₂]
    field_simp
  · rw [hB, h₂]
    field_simp

/-- In the centered branch with positive second moment, two-point powers exhaust attainment. -/
theorem attains_bound2_iff (w : Functional) (h₁ : moment w 1 = 0) (h₂ : 0 < moment w 2)
    (hB : 0 < bound2 w) :
    J w = (bound2 w : EReal) ↔
      ∃ (a b α : ℝ) (hb : 0 < b), 0 < α ∧ w = cauchyPower (twoPoint a b hb) α := by
  constructor
  · intro h
    let s := bound2 w
    let a := moment w 3 / moment w 2
    let b := s * moment w 2
    have hb : 0 < b := mul_pos hB h₂
    have hp : s ∈ Ip w := mem_Ip_of_index_eq h
    have hq : cauchyPower w s ((X ^ 2 - C a * X - C b) ^ 2) = 0 := by
      rw [bound2_certificate w s h₁ h₂.ne']
      simp [s]
    have he := eq_twoPoint_of_recurrence hb (by rw [moment_power_one, h₁, mul_zero])
      (fun p => square_zero_mul _ hp.2 _ hq p)
    exact ⟨a, b, s⁻¹, hb, inv_pos.mpr hB, by rw [← he, inverse_power _ hB.ne']⟩
  · rintro ⟨a, b, α, hb, hα, rfl⟩
    exact (twoPoint_power_parameters a b α hb hα).1

private theorem nonpositive_boundary (w : Functional) (B : ℝ) (hB : B ≤ 0)
    (hbound : ∀ s ∈ Ip w, 0 < s → s ≤ B) :
    Ip w = {0} ∧ J w = 0 ∧ (J w = (B : EReal) ↔ B = 0) := by
  have h := Ip_eq_zero w fun s hs hp => not_lt_of_ge ((hbound s hs hp).trans hB) hp
  refine ⟨h, index_eq_zero h, ?_⟩
  rw [index_eq_zero h]
  change ((0 : ℝ) : EReal) = (B : EReal) ↔ B = 0
  exact EReal.coe_injective.eq_iff.trans eq_comm

/-- The corrected first bound, with the complete nonpositive-bound equality criterion. -/
theorem bound1_boundary (w : Functional) (hm : moment w 1 ≠ 0) :
    J w ≤ (↑(max 0 (bound1 w)) : EReal) ∧
      (bound1 w ≤ 0 → Ip w = {0} ∧ J w = 0 ∧ (J w = (bound1 w : EReal) ↔ bound1 w = 0)) :=
  ⟨index_le_max_of_pos_bound (fun _ hs h => le_bound1 hm hs h),
    fun hB => nonpositive_boundary w _ hB (fun _ hs h => le_bound1 hm hs h)⟩

/-- The corrected second bound, with the complete nonpositive-bound equality criterion. -/
theorem bound2_boundary (w : Functional) (h₁ : moment w 1 = 0) (h₂ : 0 < moment w 2) :
    J w ≤ (↑(max 0 (bound2 w)) : EReal) ∧
      (bound2 w ≤ 0 → Ip w = {0} ∧ J w = 0 ∧ (J w = (bound2 w : EReal) ↔ bound2 w = 0)) :=
  ⟨index_le_max_of_pos_bound (fun _ hs h => le_bound2 h₁ h₂ hs h),
    fun hB => nonpositive_boundary w _ hB (fun _ hs h => le_bound2 h₁ h₂ hs h)⟩

/-- Theorem 3.1(c), the remaining finite-index branch. -/
theorem centered_nonpositive_second (w : Functional) (h₁ : moment w 1 = 0)
    (h₂ : moment w 2 ≤ 0) (hw : w ≠ dirac 0) : Ip w = {0} ∧ J w = 0 := by
  have hz : Ip w = {0} := by
    apply Ip_eq_zero
    intro s hs hp
    have hm : moment (cauchyPower w s) 2 = s * moment w 2 := by
      rw [moment_power_two, h₁]
      ring
    have hsq : 0 ≤ moment (cauchyPower w s) 2 := hs.2 X
    have hzero : cauchyPower w s (X ^ 2) = 0 := by
      change moment (cauchyPower w s) 2 = 0
      rw [hm]
      exact le_antisymm (mul_nonpos_of_nonneg_of_nonpos hp.le h₂) (hm ▸ hsq)
    have he : cauchyPower w s = dirac 0 := by
      apply eq_dirac_of_recurrence
      intro p
      simpa using square_zero_mul _ hs.2 X hzero p
    apply hw
    rw [← inverse_power w hp.ne', he, ← cauchyPower_zero (dirac 0), cauchyPower_mul, zero_mul,
      cauchyPower_zero]
  exact ⟨hz, index_eq_zero hz⟩

/-- The origin Dirac has every nonnegative exponent and an infinite index. -/
theorem dirac_zero_index : Ip (dirac 0) = Set.Ici 0 ∧ J (dirac 0) = ⊤ := by
  have h : Ip (dirac 0) = Set.Ici 0 := by
    ext s
    refine ⟨fun hs => hs.1, fun hs => ⟨hs, ?_⟩⟩
    rw [← cauchyPower_zero (dirac 0), cauchyPower_mul, zero_mul, cauchyPower_zero]
    exact dirac_positive 0
  refine ⟨h, (EReal.eq_top_iff_forall_lt _).mpr fun y => ?_⟩
  have hm : max 0 (y + 1) ∈ Ip (dirac 0) := by
    rw [h]
    exact le_max_left _ _
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by
    have := le_max_right (0 : ℝ) (y + 1)
    linarith)) (le_index hm)

/-- The two positive-bound classifications and their literal nonpositive-bound boundaries. -/
theorem result (w : Functional) :
    (moment w 1 ≠ 0 →
      (J w = (bound1 w : EReal) ↔ bound1 w = 0 ∨
        (0 < bound1 w ∧ w = cauchyPower (dirac (bound1 w * moment w 1)) (bound1 w)⁻¹))) ∧
    (moment w 1 = 0 → ∀ h₂ : 0 < moment w 2,
      (J w = (bound2 w : EReal) ↔ bound2 w = 0 ∨
        ∃ hB : 0 < bound2 w, w = cauchyPower
          (twoPoint (moment w 3 / moment w 2) (bound2 w * moment w 2) (mul_pos hB h₂))
          (bound2 w)⁻¹)) := by
  constructor
  · intro h₁
    by_cases hB : 0 < bound1 w
    · rw [attains_bound1_iff w h₁ hB]
      refine ⟨?_, ?_⟩
      · rintro ⟨c, α, hc, hα, rfl⟩
        obtain ⟨_, ha, hc'⟩ := dirac_power_parameters c α hc hα
        exact Or.inr ⟨hB, congrArg₂ (fun x t => cauchyPower (dirac x) t) hc' ha⟩
      · rintro (hz | ⟨_, hw⟩)
        · exact (hB.ne' hz).elim
        · exact ⟨_, _, mul_ne_zero hB.ne' h₁, inv_pos.mpr hB, hw⟩
    · rw [((bound1_boundary w h₁).2 (le_of_not_gt hB)).2.2]
      simp [hB]
  · intro h₁ h₂
    by_cases hB : 0 < bound2 w
    · rw [attains_bound2_iff w h₁ h₂ hB]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, α, hb, hα, rfl⟩
        obtain ⟨_, ha, hc, hd, _, _⟩ := twoPoint_power_parameters a b α hb hα
        refine Or.inr ⟨hB, ?_⟩
        apply congrArg₂ cauchyPower _ ha
        let support (x : {p : ℝ × ℝ // 0 < p.2}) := twoPoint x.1.1 x.1.2 x.2
        exact congrArg support
          (show (⟨(a, b), hb⟩ : {p : ℝ × ℝ // 0 < p.2}) =
              ⟨(_, _), mul_pos hB h₂⟩ from Subtype.ext (Prod.ext hc hd))
      · rintro (hz | ⟨_, hw⟩)
        · exact (hB.ne' hz).elim
        · exact ⟨_, _, _, mul_pos hB h₂, inv_pos.mpr hB, hw⟩
    · rw [((bound2_boundary w h₁ h₂).2 (le_of_not_gt hB)).2.2]
      simp [hB]

end

end D5.S3.Analytic.ChammamCauchyPositivity
