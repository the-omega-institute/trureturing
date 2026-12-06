/- GID: D5/S3/Analytic/Polynomial/DencilEndpointCertificate
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite23.odd_endpoint_minimum_le_23; instance=D5/S3/Analytic/Polynomial/DencilEndpointFinite.degree_5_checked
   digest: Bernstein certification of polynomial secants for Dencil's endpoint inequality. -/
import D5.S3.Analytic.Polynomial.DencilEndpointMinimum
import D5.S3.Analytic.Polynomial.DencilIntegerBernstein

/-!
# Polynomial secants for Dencil's endpoint minimum

The substitution `x = 2y - 1` takes the comparison interval to `[0, 1]`.
Removing the constant term and dividing by `2y` gives a polynomial with
the value of the secant at `y = 0` defined by polynomial evaluation.
-/

noncomputable section

open Finset Polynomial
open scoped BigOperators

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- The polynomial extension of the secant based at `x = -1`, in the coordinate
`y = (x + 1) / 2`. -/
private def endpointSecant (α : ℝ) (n : ℕ) : ℝ[X] :=
  C (1 / 2) * ((Q α n).comp (C 2 * X - 1)).divX

/-- The shifted Chebyshev polynomial with its constant coefficient removed and
its remaining coefficients shifted down by one power. -/
def chebyshevSecantNumerator (k : ℕ) : ℤ[X] :=
  ((Polynomial.Chebyshev.U ℤ (k : ℤ)).comp (C 2 * X - 1)).divX

private theorem map_chebyshevSecantNumerator (k : ℕ) :
    (chebyshevSecantNumerator k).map (Int.castRingHom ℝ) =
      ((Polynomial.Chebyshev.U ℝ (k : ℤ)).comp (C 2 * X - 1)).divX := by
  have hmap : ∀ p : ℤ[X], (p.divX).map (Int.castRingHom ℝ) =
      (p.map (Int.castRingHom ℝ)).divX := by
    intro p
    ext i
    simp
  rw [chebyshevSecantNumerator, hmap, map_comp, Polynomial.Chebyshev.map_U]
  have hshift : (C (2 : ℤ) * X - 1).map (Int.castRingHom ℝ) = C 2 * X - 1 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, Polynomial.map_one]
    rfl
  rw [hshift]

/-- The secant is a sum of integer Chebyshev numerators weighted by the signed lags. -/
private theorem endpointSecant_eq_sum (α : ℝ) (n : ℕ) :
    endpointSecant α n = ∑ k ∈ range (n - 1),
      C ((((k : ℝ) + 1) * beta α n (k + 1)) / 2) *
        (chebyshevSecantNumerator k).map (Int.castRingHom ℝ) := by
  unfold endpointSecant Q
  rw [Polynomial.sum_comp, ← divX_hom_toFun, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [divX_hom_toFun, C_mul_comp, divX_C_mul, map_chebyshevSecantNumerator, ← mul_assoc, ← C_mul]
  congr 2
  ring

/-- The endpoint difference factors through the secant, including at `y = 0`. -/
private theorem endpoint_difference_eq (α : ℝ) (n : ℕ) (y : ℝ) :
    (Q α n).eval (2 * y - 1) - (Q α n).eval (-1) =
      (2 * y) * (endpointSecant α n).eval y := by
  have h := congrArg (fun p : ℝ[X] => p.eval y)
    (Polynomial.divX_mul_X_add ((Q α n).comp (C 2 * X - 1)))
  have hc : ((Q α n).comp (C 2 * X - 1)).coeff 0 = (Q α n).eval (-1) := by
    rw [coeff_zero_eq_eval_zero]
    simp [eval_comp]
  simp only [eval_add, eval_mul, eval_X, eval_C, hc, eval_comp, eval_sub, eval_one] at h
  simp only [endpointSecant, eval_mul, eval_C]
  linarith only [h]

/-! The parameter (t = (\alpha - 1)/(2 - \alpha)) takes the open parameter
interval to the positive half-line. The coefficient products below clear the
factors left in the recurrence after dividing by the negative first coefficient. -/

private def parameter (t : ℝ) : ℝ := (1 + 2 * t) / (1 + t)

private def parameterScale (t : ℝ) : ℝ := t / (1 + t)^2

def linearFactor (p : ℕ) : ℤ[X] := C (p : ℤ) + C ((p : ℤ) + 1) * X

private def realEval (t : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) t

private theorem eval_factor (t : ℝ) (p : ℕ) :
    realEval t (linearFactor p) = p + ((p : ℝ) + 1) * t := by
  simp [realEval, linearFactor]

def factors (n start count : ℕ) : ℤ[X] :=
  ∏ i ∈ range count, linearFactor (n - 1 - (start + i))

private theorem factors_add (n i j : ℕ) :
    factors n 0 (i + j) = factors n 0 i * factors n i j := by
  simp [factors, Finset.prod_range_add]

private theorem factors_succ (n j : ℕ) :
    factors n 0 (j + 1) = factors n 0 j * linearFactor (n - 1 - j) := by
  simp [factors, Finset.prod_range_succ]

private theorem factors_pos {n j : ℕ} (hj : j < n) {t : ℝ} (ht : 0 ≤ t) :
    0 < realEval t (factors n 0 j) := by
  rw [factors, map_prod]
  apply Finset.prod_pos
  intro i hi
  rw [zero_add, eval_factor]
  have hp : 0 < (n - 1 - i : ℕ) := by
    have := mem_range.mp hi
    omega
  have hp' : 0 < ((n - 1 - i : ℕ) : ℝ) := by exact_mod_cast hp
  positivity

def commonDenominator (n : ℕ) : ℤ[X] :=
  C (n.factorial : ℤ) * factors n 0 (n - 1)

private theorem commonDenominator_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    0 < realEval t (commonDenominator n) := by
  have hf := factors_pos (n := n) (j := n - 1) (by omega) ht
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  simpa [commonDenominator, realEval] using mul_pos hfac hf

def normalizedNumerator (n m : ℕ) : ℤ[X] :=
  C (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ)) *
    ∏ i ∈ range m, C ((n - (i + 3) : ℕ) : ℤ) *
      (C ((i : ℤ) + 2) + C ((i : ℤ) + 1) * X)

def coefficientScale (n j : ℕ) : ℤ[X] :=
  C ((n.factorial / j.factorial : ℕ) : ℤ) * factors n (j - 1) (n - j)

def clearedNormalized (n j : ℕ) : ℤ[X] :=
  coefficientScale n j * (1 + X)^2 * normalizedNumerator n (j - 3)

def clearedRatio (n j : ℕ) : ℤ[X] :=
  coefficientScale n j * X *
    (if j = 2 then C ((n - 1 : ℕ) : ℤ) else normalizedNumerator n (j - 3))

private theorem parameter_denom {t : ℝ} (ht : 0 ≤ t) {n j : ℕ} (hj : j < n) :
    (j : ℝ) + 1 - parameter t - n =
      -realEval t (linearFactor (n - j)) / (1 + t) := by
  rw [eval_factor, Nat.cast_sub hj.le, parameter]
  have h : 1 + t ≠ 0 := by positivity
  field_simp
  ring

private theorem ratio_two {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 3 ≤ n) :
    coeff (parameter t) n 2 =
      (-coeff (parameter t) n 1) * (((n - 1 : ℕ) : ℝ) * t /
        (2 * realEval t (linearFactor (n - 1)))) := by
  have h : 1 + t ≠ 0 := by positivity
  have hn1 : 1 ≤ n := by omega
  have he : (1 : ℝ) - parameter t = -t / (1 + t) := by
    unfold parameter
    field_simp
    ring
  have hd := parameter_denom ht (n := n) (j := 1) (by omega)
  simp only [Nat.cast_one] at hd
  rw [show (2 : ℕ) = 1 + 1 by rfl, coeff_succ]
  simp only [Nat.cast_one]
  rw [he, hd]
  rw [eval_factor, Nat.cast_sub hn1]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hF : (n : ℝ) - 1 + ((n : ℝ) - 1 + 1) * t ≠ 0 := by
    have ha : 0 ≤ ((n : ℝ) - 1 + 1) * t :=
      mul_nonneg (by linarith) ht
    linarith
  field_simp
  ring

private theorem normalized_step {t : ℝ} (ht : 0 ≤ t) {n i : ℕ} (hi : i + 2 < n) :
    (((i + 2 : ℕ) : ℝ) - parameter t) * (((i + 2 : ℕ) : ℝ) - n) /
        ((((i + 2 : ℕ) : ℝ) + 1) * (((i + 2 : ℕ) : ℝ) + 1 - parameter t - n)) =
      ((n - (i + 2) : ℕ) : ℝ) * ((i : ℝ) + 1 + (i : ℝ) * t) /
        ((((i + 2 : ℕ) : ℝ) + 1) * realEval t (linearFactor (n - (i + 2)))) := by
  have h : 1 + t ≠ 0 := by positivity
  have hF : 0 < realEval t (linearFactor (n - (i + 2))) := by
    rw [eval_factor]
    have hp : 0 < ((n - (i + 2) : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - (i + 2) by omega)
    positivity
  have hi' : (i + 2 : ℕ) ≤ n := by omega
  rw [parameter_denom ht hi, Nat.cast_sub hi', parameter]
  push_cast
  field_simp [hF.ne']
  ring

private theorem eval_normalizedNumerator_succ (t : ℝ) (n m : ℕ) :
    realEval t (normalizedNumerator n (m + 1)) =
      realEval t (normalizedNumerator n m) *
        ((n - (m + 3) : ℕ) : ℝ) * ((m : ℝ) + 2 + ((m : ℝ) + 1) * t) := by
  simp [normalizedNumerator, Finset.prod_range_succ, realEval, mul_assoc]

private theorem ratio_normalized {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (m : ℕ)
    (hm : 3 + m ≤ n) :
    coeff (parameter t) n (3 + m) =
      (-coeff (parameter t) n 1) *
        (t * realEval t (normalizedNumerator n m) /
          (((3 + m).factorial : ℝ) * realEval t (factors n 0 (2 + m)))) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    have h := normalized_step ht (n := n) (i := 0) (by omega)
    rw [show (3 : ℕ) = 2 + 1 by rfl, coeff_succ, h, ratio_two ht (by omega)]
    rw [show (2 : ℕ) = 1 + 1 by rfl, factors_succ]
    have hone : factors n 0 1 = linearFactor (n - 1) := by simp [factors]
    simp [hone, normalizedNumerator, realEval, show n - 1 - 1 = n - 2 by omega,
      Nat.factorial, div_eq_mul_inv, mul_inv_rev]
    ring
  | succ m ih =>
    rw [show 3 + (m + 1) = (3 + m) + 1 by omega, coeff_succ, ih (by omega)]
    have hstep := normalized_step ht (i := m + 1) (n := n) (by omega)
    rw [show m + 1 + 2 = 3 + m by omega] at hstep
    rw [hstep, eval_normalizedNumerator_succ, show 2 + (m + 1) = (2 + m) + 1 by omega,
      factors_succ, Nat.factorial_succ, map_mul]
    rw [show n - 1 - (2 + m) = n - (3 + m) by omega]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    have he : (3 + (m : ℝ) + 1) = (m : ℝ) + 4 := by ring
    rw [he]
    ring

private theorem scale_factorial {n j : ℕ} (hj₀ : 1 ≤ j) (hj : j ≤ n) (t : ℝ) :
    realEval t (coefficientScale n j) * ((j.factorial : ℕ) : ℝ) *
      realEval t (factors n 0 (j - 1)) = realEval t (commonDenominator n) := by
  have hF : ((n.factorial / j.factorial : ℕ) : ℝ) * (j.factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)
  rw [coefficientScale, commonDenominator, map_mul, map_mul,
    show n - 1 = (j - 1) + (n - j) by omega, factors_add, map_mul]
  have hC (k : ℕ) : realEval t (C (k : ℤ)) = (k : ℝ) := by simp [realEval]
  rw [hC, hC, mul_right_comm _ _ (j.factorial : ℝ), hF]
  ring

private theorem eval_clearedRatio {n j : ℕ} (hj₀ : 2 ≤ j) (hj : j ≤ n)
    (hn : 3 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    realEval t (clearedRatio n j) * (-coeff (parameter t) n 1) =
      realEval t (commonDenominator n) * coeff (parameter t) n j := by
  have hf : realEval t (factors n 0 (j - 1)) ≠ 0 :=
    (factors_pos (by omega) ht).ne'
  have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
  have hs := scale_factorial (by omega) hj t
  rw [clearedRatio, map_mul, map_mul]
  have hx : realEval t X = t := by simp [realEval]
  rw [hx]
  by_cases h : j = 2
  · subst j
    have hf' : factors n 0 (2 - 1) = linearFactor (n - 1) := by simp [factors]
    rw [ite_eq_left rfl, ratio_two ht hn]
    rw [hf'] at hf hs
    norm_num [Nat.factorial] at hs
    rw [← hs]
    have hc : realEval t (C ((n - 1 : ℕ) : ℤ)) = ((n - 1 : ℕ) : ℝ) := by
      simp [realEval]
    rw [hc]
    field_simp [hf]
  · have hj₃ : 3 ≤ j := by omega
    rw [ite_eq_right h]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj₃
    rw [ratio_normalized ht m hj, ← hs,
      show 3 + m - 1 = 2 + m by omega, show 3 + m - 3 = m by omega]
    rw [show 3 + m - 1 = 2 + m by omega] at hf
    field_simp [hf, hfac]

private theorem eval_clearedNormalized {n j : ℕ} (hj₀ : 3 ≤ j) (hj : j ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    realEval t (clearedNormalized n j) *
        ((-coeff (parameter t) n 1) * parameterScale t) =
      realEval t (commonDenominator n) * coeff (parameter t) n j := by
  have hr := eval_clearedRatio (by omega) hj (by omega) ht
  rw [clearedRatio, map_mul, map_mul, ite_eq_right (by omega)] at hr
  rw [clearedNormalized, map_mul, map_mul, map_pow, map_add, map_one]
  have hx : realEval t X = t := by simp [realEval]
  rw [hx] at hr ⊢
  have ht₁ : 1 + t ≠ 0 := by positivity
  unfold parameterScale
  calc
    _ = (realEval t (coefficientScale n j) * t *
          realEval t (normalizedNumerator n (j - 3))) * (-coeff (parameter t) n 1) := by
      field_simp
    _ = _ := hr

def clearedLag (n k : ℕ) : ℤ[X] :=
  commonDenominator n * clearedNormalized n (k + 1) -
    ∑ j ∈ range (n - (k + 1)), clearedRatio n (j + 2) * clearedNormalized n (j + 2 + k)

private theorem eval_clearedLag {n k : ℕ} (hk₀ : 2 ≤ k) (hk : k < n)
    {t : ℝ} (ht : 0 ≤ t) :
    realEval t (clearedLag n k) * ((-coeff (parameter t) n 1)^2 * parameterScale t) =
      realEval t (commonDenominator n)^2 * beta (parameter t) n k := by
  let D := realEval t (commonDenominator n)
  let f := -coeff (parameter t) n 1
  let s := parameterScale t
  have hnormalized := eval_clearedNormalized (n := n) (j := k + 1) (by omega) (by omega) ht
  have hcorr (j : ℕ) (hj : j ∈ range (n - (k + 1))) :
      (realEval t (clearedRatio n (j + 2)) *
          realEval t (clearedNormalized n (j + 2 + k))) * (f^2 * s) =
        D^2 * (coeff (parameter t) n (j + 2) * coeff (parameter t) n (j + 2 + k)) := by
    have := mem_range.mp hj
    have hr := eval_clearedRatio (n := n) (j := j + 2) (by omega) (by omega) (by omega) ht
    have hn := eval_clearedNormalized (n := n) (j := j + 2 + k) (by omega) (by omega) ht
    calc
      _ = (realEval t (clearedRatio n (j + 2)) * f) *
          (realEval t (clearedNormalized n (j + 2 + k)) * (f * s)) := by ring
      _ = _ := by dsimp [D, f, s]; rw [hr, hn]; ring
  have hfirst :
      D * realEval t (clearedNormalized n (k + 1)) * (f^2 * s) =
        D^2 * (f * coeff (parameter t) n (k + 1)) := by
    calc
      _ = D * f * (realEval t (clearedNormalized n (k + 1)) * (f * s)) := by ring
      _ = _ := by dsimp [D, f, s]; rw [hnormalized]; ring
  have hsplit : n - k = (n - (k + 1)) + 1 := by omega
  rw [clearedLag, beta, hsplit, Finset.sum_range_succ', map_sub, map_mul, map_sum, sub_mul,
    Finset.sum_mul]
  simp_rw [map_mul]
  change D * realEval t (clearedNormalized n (k + 1)) * (f^2 * s) - _ = _
  rw [hfirst]
  have heq := Finset.sum_congr rfl hcorr
  rw [heq, ← Finset.mul_sum]
  simp only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
  dsimp [f, D]
  ring

/-- Integer parameter polynomials giving the weights of twice the cleared
endpoint secant in the shifted Chebyshev basis. -/
def endpointWeights (n k : ℕ) : ℤ[X] :=
  if 0 < k then C ((k : ℤ) + 1) * clearedLag n (k + 1) else 0

/-- The denominator and the first-coefficient normalization are squared in the
lag correlation. The factor (t/(1+t)^2) removes its common endpoint zero. -/
private theorem endpointSecant_clear (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    (∑ k ∈ range (n - 1), realEval t (endpointWeights n k) *
      realEval y (chebyshevSecantNumerator k)) *
        ((-coeff (parameter t) n 1)^2 * parameterScale t) =
      2 * realEval t (commonDenominator n)^2 * (endpointSecant (parameter t) n).eval y := by
  rw [endpointSecant_eq_sum, eval_finsetSum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [eval_mul, eval_C, ← eval₂_eq_eval_map]
  change _ = 2 * realEval t (commonDenominator n)^2 *
    ((((k : ℝ) + 1) * beta (parameter t) n (k + 1) / 2) *
      realEval y (chebyshevSecantNumerator k))
  by_cases h : k = 0
  · subst k
    simp [endpointWeights, chebyshevSecantNumerator, Polynomial.Chebyshev.U_zero, realEval]
  · have hk' := mem_range.mp hk
    have hlag := eval_clearedLag (n := n) (k := k + 1) (by omega) (by omega) ht
    rw [endpointWeights, ite_eq_left (by omega), map_mul]
    have hc : realEval t (C ((k : ℤ) + 1)) = (k : ℝ) + 1 := by simp [realEval]
    rw [hc]
    calc
      _ = (((k : ℝ) + 1) * realEval y (chebyshevSecantNumerator k)) *
          (realEval t (clearedLag n (k + 1)) *
            ((-coeff (parameter t) n 1)^2 * parameterScale t)) := by ring
      _ = _ := by rw [hlag]; ring

private theorem parameterScale_pos {t : ℝ} (ht : 0 < t) : 0 < parameterScale t := by
  unfold parameterScale
  positivity

private theorem first_coefficient_neg {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    coeff (parameter t) n 1 < 0 := by
  have hpar : 0 < parameter t := by unfold parameter; positivity
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [coeff_one]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hpar (by linarith))) (by linarith)

private theorem endpointSecant_nonneg_iff_cleared {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    0 ≤ (endpointSecant (parameter t) n).eval y ↔
      0 ≤ ∑ k ∈ range (n - 1), realEval t (endpointWeights n k) *
        realEval y (chebyshevSecantNumerator k) := by
  have hs := mul_pos (sq_pos_of_neg (first_coefficient_neg hn ht)) (parameterScale_pos ht)
  have hD := mul_pos (by norm_num : (0 : ℝ) < 2)
    (sq_pos_of_pos (commonDenominator_pos (n := n) (by omega) ht.le))
  rw [← mul_nonneg_iff_of_pos_left hD, ← endpointSecant_clear n ht.le,
    mul_nonneg_iff_of_pos_right (by simpa only [neg_sq] using hs)]

/-- A nonnegative cleared secant over the positive parameter half-line gives
the original endpoint inequality over the paper's full parameter interval. -/
private theorem endpoint_minimum_of_cleared {n : ℕ} (hn : 3 ≤ n)
    (hcert : ∀ t > 0, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ∑ k ∈ range (n - 1), realEval t (endpointWeights n k) *
        realEval y (chebyshevSecantNumerator k))
    {α x : ℝ} (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  rcases eq_or_lt_of_le hα₂ with rfl | hα₂
  · exact (param_two_endpoint_minimum (by omega) x).le
  let t := (α - 1) / (2 - α)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have htα : parameter t = α := by
    have hd : 2 - α ≠ 0 := by linarith
    have hs : 1 + t ≠ 0 := by positivity
    apply (div_eq_iff hs).2
    dsimp [t]
    field_simp
    ring
  let y := (x + 1) / 2
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hsec := (endpointSecant_nonneg_iff_cleared hn ht y).mpr (hcert t ht y hy)
  rw [htα] at hsec
  have hdiff := endpoint_difference_eq α n y
  rw [show 2 * y - 1 = x by dsimp [y]; ring] at hdiff
  apply sub_nonneg.mp
  rw [hdiff]
  exact mul_nonneg (mul_nonneg (by norm_num) hy.1) hsec

/-- The coefficient of the (i)-th power of the parameter, as a polynomial in
the unit-interval comparison variable. -/
def endpointPowerRow (n i : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n - 1), C ((endpointWeights n k).coeff i) * chebyshevSecantNumerator k

private theorem linearFactor_degree_le (p : ℕ) : (linearFactor p).natDegree ≤ 1 := by
  unfold linearFactor
  exact (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)))

private theorem factors_degree_le (n start count : ℕ) :
    (factors n start count).natDegree ≤ count := by
  induction count with
  | zero => simp [factors]
  | succ count ih =>
    rw [factors, Finset.prod_range_succ, ← factors]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (linearFactor_degree_le _))

private theorem normalizedNumerator_degree_le (n m : ℕ) :
    (normalizedNumerator n m).natDegree ≤ m := by
  unfold normalizedNumerator
  apply (natDegree_C_mul_le _ _).trans
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ((natDegree_C_mul_le _ _).trans ?_))
    exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
      ((natDegree_C_mul_le _ _).trans (by simp)))

private theorem coefficientScale_degree_le (n j : ℕ) :
    (coefficientScale n j).natDegree ≤ n - j :=
  (natDegree_C_mul_le _ _).trans (factors_degree_le _ _ _)

private theorem clearedRatio_degree_le {n j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n) :
    (clearedRatio n j).natDegree ≤ n - 1 := by
  unfold clearedRatio
  have hscale : (coefficientScale n j * (X : ℤ[X])).natDegree ≤ n - j + 1 :=
    natDegree_mul_le.trans (by simpa using Nat.add_le_add_right (coefficientScale_degree_le n j) 1)
  by_cases he : j = 2
  · rw [ite_eq_left he]
    have hh := natDegree_mul_le (p := coefficientScale n j * X)
      (q := C (((n - 1 : ℕ) : ℤ)))
    simp only [natDegree_C, add_zero] at hh
    exact hh.trans (hscale.trans (by omega))
  · rw [ite_eq_right he]
    exact natDegree_mul_le.trans
      ((Nat.add_le_add hscale (normalizedNumerator_degree_le n (j - 3))).trans (by omega))

private theorem clearedNormalized_degree_le {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n) :
    (clearedNormalized n j).natDegree ≤ n - 1 := by
  unfold clearedNormalized
  have hpow : ((1 + X : ℤ[X])^2).natDegree ≤ 2 := by
    have hx : (1 + X : ℤ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp)
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hx)
  exact natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (coefficientScale_degree_le n j) hpow))
      (normalizedNumerator_degree_le n (j - 3))).trans (by omega))

private theorem commonDenominator_degree_le (n : ℕ) :
    (commonDenominator n).natDegree ≤ n - 1 :=
  (natDegree_C_mul_le _ _).trans (factors_degree_le _ _ _)

private theorem clearedLag_degree_le {n k : ℕ} (hk₀ : 2 ≤ k) (hk : k < n) :
    (clearedLag n k).natDegree ≤ 2 * n - 2 := by
  unfold clearedLag
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans
      ((Nat.add_le_add (commonDenominator_degree_le n)
        (clearedNormalized_degree_le (by omega) (by omega))).trans (by omega))
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' := mem_range.mp hj
    exact natDegree_mul_le.trans
      ((Nat.add_le_add (clearedRatio_degree_le (by omega) (by omega))
        (clearedNormalized_degree_le (by omega) (by omega))).trans (by omega))

private theorem endpointWeights_degree_le {n k : ℕ} (hk : k < n - 1) :
    (endpointWeights n k).natDegree ≤ 2 * n - 2 := by
  unfold endpointWeights
  split_ifs with h
  · exact (natDegree_C_mul_le _ _).trans (clearedLag_degree_le (by omega) (by omega))
  · simp

private theorem endpointPowerRow_degree_le (n i : ℕ) :
    (endpointPowerRow n i).natDegree ≤ n - 3 := by
  unfold endpointPowerRow
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' := mem_range.mp hk
  apply (natDegree_C_mul_le _ _).trans
  unfold chebyshevSecantNumerator
  rw [natDegree_divX_eq_natDegree_tsub_one]
  have hlin : (C (2 : ℤ) * X - 1).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hc := (natDegree_comp_le (p := Polynomial.Chebyshev.U ℤ (k : ℤ))).trans
    (Nat.mul_le_mul_left _ hlin)
  rw [Polynomial.Chebyshev.natDegree_U_natCast, mul_one] at hc
  omega

private theorem endpointPowerRow_eval_sum (n : ℕ) (t y : ℝ) :
    (∑ i ∈ range (2 * n - 1), t^i * realEval y (endpointPowerRow n i)) =
      ∑ k ∈ range (n - 1), realEval t (endpointWeights n k) *
        realEval y (chebyshevSecantNumerator k) := by
  have hc (i : ℤ) (u : ℝ) : realEval u (C i) = (i : ℝ) := by simp [realEval]
  have hx (u : ℝ) : realEval u X = u := by simp [realEval]
  simp only [endpointPowerRow, map_sum, map_mul, hc, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have hdeg := endpointWeights_degree_le hk'
  have hr := (endpointWeights n k).as_sum_range_C_mul_X_pow'
    (show (endpointWeights n k).natDegree < 2 * n - 1 by omega)
  rw [congrArg (realEval t) hr, map_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  simp only [map_mul, map_pow, hc, hx]
  ring

/-- The power row of the certificate with margin, using the program's
factor of 5000 and subtracting the square of the common denominator.
The cleared Chebyshev weights represent twice the normalized secant. -/
def endpointMarginRow (n i : ℕ) : ℤ[X] :=
  C 2500 * endpointPowerRow n i - C ((commonDenominator n ^ 2).coeff i)

private theorem endpointMarginRow_degree_le (n i : ℕ) :
    (endpointMarginRow n i).natDegree ≤ n - 3 := by
  unfold endpointMarginRow
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (endpointPowerRow_degree_le n i)) (by simp))

private theorem endpointMarginRow_eval_sum {n : ℕ} (hn : 0 < n) (t y : ℝ) :
    (∑ i ∈ range (2 * n - 1), t^i * realEval y (endpointMarginRow n i)) =
      2500 * (∑ k ∈ range (n - 1), realEval t (endpointWeights n k) *
        realEval y (chebyshevSecantNumerator k)) - realEval t (commonDenominator n)^2 := by
  have hD := (natDegree_pow_le (p := commonDenominator n) (n := 2)).trans
    (Nat.mul_le_mul_left 2 (commonDenominator_degree_le n))
  have hpow : (commonDenominator n ^ 2).natDegree < 2 * n - 1 := by omega
  have hd := (commonDenominator n ^ 2).as_sum_range_C_mul_X_pow' hpow
  have hc (u : ℝ) (z : ℤ) : realEval u (C z) = (z : ℝ) := by simp [realEval]
  have hx : realEval t X = t := by simp [realEval]
  have he := congrArg (realEval t) hd
  rw [map_pow, map_sum] at he
  simp only [map_mul, map_pow, hc, hx] at he
  have hc2500 : ((2500 : ℤ) : ℝ) = 2500 := by norm_num
  simp only [endpointMarginRow, map_sub, map_mul, hc, hc2500, mul_sub, sum_sub_distrib]
  rw [← endpointPowerRow_eval_sum, Finset.mul_sum, he]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- Certifying the finitely many parameter coefficient rows proves Dencil's
endpoint comparison throughout both original variable intervals. -/
theorem endpoint_minimum_of_integer_rows {n scale : ℕ} (hn : 3 ≤ n)
    (hs : 0 < scale) (hdiv : ∀ k ≤ n - 3, (n - 3).choose k ∣ scale)
    (hrows : ∀ i < 2 * n - 1, IntegerBernsteinCertificate (n - 3)
      (fun j ↦ integerBernstein (n - 3) scale j (endpointMarginRow n i)))
    {α x : ℝ} (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  apply endpoint_minimum_of_cleared hn _ hα hα₂ hx₀ hx₁
  intro t ht y hy
  have hsum : 0 ≤ ∑ i ∈ range (2 * n - 1), t^i * realEval y (endpointMarginRow n i) := by
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (pow_nonneg ht.le _)
      (IntegerBernsteinCertificate.polynomial_nonneg (endpointMarginRow_degree_le n i) hs
        hdiv (hrows i (mem_range.mp hi)) hy)
  rw [endpointMarginRow_eval_sum (by omega)] at hsum
  linarith only [hsum, sq_nonneg (realEval t (commonDenominator n))]

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
