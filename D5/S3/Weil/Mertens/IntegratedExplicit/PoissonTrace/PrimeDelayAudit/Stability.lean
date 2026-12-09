/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Stability
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Stability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit bounds at and above eleven control every finite calibrated reading. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Coefficients
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants

noncomputable def residual (q : ℝ) : ℝ := (1 + q)⁻¹ ^ 2 - 1 + 2*q/(1-q)^2

noncomputable def inverseBound (q : ℝ) : ℝ := (1+2*q)/(1-residual q)

private theorem residual_factor (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    residual q = q^2 * (8-(1-q)^2)/(1-q^2)^2 := by
  have p : (1 + q) ≠ 0 := by positivity
  have m : (1 - q) ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have d : (1 - q^2) ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hq1) (show 0 < 1 + q by positivity)]
  unfold residual
  field_simp
  ring

private theorem residual_monotone {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (hy : y < 1) :
    residual x ≤ residual y := by
  have x1 := lt_of_le_of_lt xy hy
  have y0 := hx.trans xy
  rw [residual_factor x hx x1, residual_factor y y0 hy]
  have sq_xy : x^2 ≤ y^2 := pow_le_pow_left₀ hx xy _
  have hsx : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr x1) (show 0 < 1+x by positivity)]
  have hsy : 0 < 1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy) (show 0 < 1+y by positivity)]
  have denominator : (1-y^2)^2 ≤ (1-x^2)^2 :=
    pow_le_pow_left₀ hsy.le (sub_le_sub_left sq_xy 1) _
  have bracket : 8-(1-x)^2 ≤ 8-(1-y)^2 :=
    sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hy.le) (sub_le_sub_left xy 1) _) 8
  have bracket0 : 0 ≤ 8-(1-x)^2 := by
    have square : (1-x)^2 ≤ 1^2 := pow_le_pow_left₀ (sub_nonneg.mpr x1.le) (by linarith) _
    linarith
  have numerator : x^2 * (8-(1-x)^2) ≤ y^2 * (8-(1-y)^2) :=
    mul_le_mul sq_xy bracket bracket0 (sq_nonneg y)
  apply (div_le_div_iff₀ (sq_pos_of_pos hsx) (sq_pos_of_pos hsy)).2
  exact mul_le_mul numerator denominator (sq_nonneg _) (mul_nonneg (sq_nonneg y) (bracket0.trans bracket))

private theorem reciprocal_sqrt_bound (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (cert : 1 ≤ b^2*a) : 1/Real.sqrt a ≤ b := by
  have sq := Real.sq_sqrt ha.le
  have b0 : 0 ≤ b * Real.sqrt a := mul_nonneg hb (Real.sqrt_nonneg _)
  have mulSq : (b * Real.sqrt a)^2 = b^2 * a := by rw [mul_pow, sq]
  apply (div_le_iff₀ (Real.sqrt_pos.2 ha)).2
  by_contra! small
  have smallSq : (b * Real.sqrt a)^2 < 1^2 := pow_lt_pow_left₀ small b0 (by decide)
  nlinarith

private theorem invBound_monotone {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y < 1)
    (margin : residual y < 1) :
    residual x < 1 ∧ inverseBound x ≤ inverseBound y := by
  have monotone := residual_monotone x0 xy y1
  have hx := lt_of_le_of_lt monotone margin
  refine ⟨hx, ?_⟩
  unfold inverseBound
  apply (div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr margin)).2
  exact mul_le_mul (by linarith) (sub_le_sub_left monotone 1) (sub_pos.mpr margin).le
    (by linarith [x0.trans xy])

theorem eleven_uniform_constant (p : ℝ) (hp : 11 ≤ p) :
    residual (1 / Real.sqrt p) < 1 ∧ inverseBound (1 / Real.sqrt p) < 9231/1000 := by
  let upper : ℝ := 301511346/1000000000
  have q0 : 0 ≤ 1 / Real.sqrt p := by positivity
  have small : 1 / Real.sqrt p ≤ upper := by
    apply reciprocal_sqrt_bound _ _ (by linarith) (by norm_num [upper])
    have hc : (1 : ℝ) ≤ upper^2 * 11 := by norm_num [upper]
    exact hc.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  have bound := invBound_monotone q0 small (by norm_num [upper])
    (by norm_num [residual, upper])
  refine ⟨bound.1, bound.2.trans_lt ?_⟩
  norm_num [inverseBound, residual, upper]

theorem thirteen_uniform_constant (p : ℝ) (hp : 13 ≤ p) :
    residual (1 / Real.sqrt p) < 1 ∧ inverseBound (1 / Real.sqrt p) < 4785/1000 := by
  let upper : ℝ := 277350099/1000000000
  have small : 1 / Real.sqrt p ≤ upper := by
    apply reciprocal_sqrt_bound _ _ (by linarith) (by norm_num [upper])
    have atThirteen : (1 : ℝ) ≤ upper^2 * 13 := by norm_num [upper]
    exact atThirteen.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  have bound := invBound_monotone (by positivity) small (by norm_num [upper])
    (by norm_num [residual, upper])
  refine ⟨bound.1, bound.2.trans_lt ?_⟩
  norm_num [inverseBound, residual, upper]

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

theorem no_reading_beyond {n j : ℕ} (past : n < j) (x : ℕ → ℝ)
    (support : ∀ i, n < i → x i = 0) (q : ℝ) :
    normalizedJump q x j = 0 := by
  unfold normalizedJump
  have vanish (k : ℕ) : x (j*(k+1)) = 0 := by
    apply support
    exact past.trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  simp only [vanish, mul_zero, tsum_zero]

/-- An explicit inverse error bound for every finite vector, using maximum
norms on the input and the calibrated jump readings. -/
theorem finite_stability {q D : ℝ} (q₀ : 0 ≤ q) (q₁ : q < 1)
    (margin : D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants.residual q < 1) (D₀ : 0 ≤ D)
    (n : ℕ) (x : ℕ → ℝ) (origin : x 0 = 0)
    (support : ∀ i, n < i → x i = 0)
    (reading : ∀ j, 0 < j → j ≤ n → |normalizedJump q x j| ≤ D) (i : ℕ) :
    |x i| ≤ D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants.inverseBound q * D := by
  let s := Finset.range (n+1)
  have zero_mem : 0 ∈ s := Finset.mem_range.mpr (Nat.succ_pos n)
  let C := s.sup' ⟨0, zero_mem⟩ (fun j => |x j|)
  have nonneg : 0 ≤ C := (abs_nonneg (x 0)).trans (Finset.le_sup' (fun j => |x j|) zero_mem)
  have x_bound (j : ℕ) : |x j| ≤ C := by
    by_cases within : j ≤ n
    · exact Finset.le_sup' (fun j => |x j|) (Finset.mem_range.mpr (Nat.lt_succ_of_le within))
    · rw [support j (lt_of_not_ge within), abs_zero]
      exact nonneg
  have y_bound (j : ℕ) (pos : 0 < j) : |normalizedJump q x j| ≤ D := by
    by_cases within : j ≤ n
    · exact reading j pos within
    · rw [no_reading_beyond (lt_of_not_ge within) x support q, abs_zero]
      exact D₀
  apply (x_bound i).trans
  have divisor : 0 < 1 - D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants.residual q := sub_pos.mpr margin
  by_cases cz : C = 0
  · rw [cz]
    unfold D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants.inverseBound
    exact mul_nonneg (div_nonneg (by positivity) divisor.le) D₀
  obtain ⟨j, _, attained⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem⟩ (fun j => |x j|)
  have attained : C = |x j| := attained
  have jpos : 0 < j := by
    by_contra! h
    have jzero : j = 0 := by omega
    exact cz (by simpa only [jzero, origin, abs_zero] using attained)
  have estimate := coefficient_bound q₀ q₁ x x_bound y_bound jpos
  have residual_eq : (1/(1+q)^2 - 1 + 2*q/(1-q)^2) =
      D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants.residual q := by
    unfold D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants.residual
    rw [inv_pow, one_div]
  rw [residual_eq] at estimate
  rw [← attained] at estimate
  unfold D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants.inverseBound
  rw [div_mul_eq_mul_div, le_div_iff₀ divisor]
  nlinarith only [estimate]

private theorem root_parameter {p : ℝ} (p_min : 11 ≤ p) :
    0 ≤ 1 / Real.sqrt p ∧ 1 / Real.sqrt p < 1 := by
  have p_pos : 0 < p := by linarith
  have lower : 1 < Real.sqrt p := by
    have square := Real.sq_sqrt p_pos.le
    by_contra! h
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg p) h 2
    nlinarith
  exact ⟨by positivity, (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

theorem stable_from_eleven {p D : ℝ} (p_min : 11 ≤ p) (D₀ : 0 ≤ D)
    (n : ℕ) (x : ℕ → ℝ) (origin : x 0 = 0)
    (support : ∀ i, n < i → x i = 0)
    (reading : ∀ j, 0 < j → j ≤ n → |normalizedJump (1/Real.sqrt p) x j| ≤ D)
    (i : ℕ) :
    |x i| ≤ (9231/1000)*D := by
  have ⟨q₀,q₁⟩ := root_parameter p_min
  have ⟨margin,constant⟩ := D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants.eleven_uniform_constant p p_min
  exact (finite_stability q₀ q₁ margin D₀ n x origin support reading i).trans
    (mul_le_mul_of_nonneg_right constant.le D₀)

theorem stable_at_thirteen {p D : ℝ} (p_min : 13 ≤ p) (D₀ : 0 ≤ D)
    (n : ℕ) (x : ℕ → ℝ) (origin : x 0 = 0)
    (support : ∀ i, n < i → x i = 0)
    (reading : ∀ j, 0 < j → j ≤ n → |normalizedJump (1/Real.sqrt p) x j| ≤ D)
    (i : ℕ) :
    |x i| ≤ (4785/1000)*D := by
  have ⟨q₀,q₁⟩ := root_parameter (by linarith : 11 ≤ p)
  have ⟨margin,constant⟩ := D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Constants.thirteen_uniform_constant p p_min
  exact (finite_stability q₀ q₁ margin D₀ n x origin support reading i).trans
    (mul_le_mul_of_nonneg_right constant.le D₀)

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit
