/- GID: D5/S3/Analytic/Polynomial/DencilEndpointCertificate
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilEndpointCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bernstein certification of polynomial secants for Dencil's endpoint inequality. -/
import D5.S3.Analytic.Polynomial.DencilEndpointMinimum
import D5.S3.Analytic.SeriesInequalities.LorentzLowDegreeCoefficientRemainder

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

open D5.S3.Analytic.SeriesInequalities.LorentzLowDegreeCoefficientRemainder
  (bernsteinCoefficient bernstein_reconstruction)

/-- The polynomial extension of the secant based at `x = -1`, in the coordinate
`y = (x + 1) / 2`. -/
def endpointSecant (α : ℝ) (n : ℕ) : ℝ[X] :=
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
theorem endpointSecant_eq_sum (α : ℝ) (n : ℕ) :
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
theorem endpoint_difference_eq (α : ℝ) (n : ℕ) (y : ℝ) :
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

private theorem Q_natDegree_le (α : ℝ) (n : ℕ) : (Q α n).natDegree ≤ n - 2 := by
  unfold Q
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.Chebyshev.natDegree_U_natCast]
  have := mem_range.mp hk
  omega

/-- The secant has degree at most `n - 3`, the degree of the Bernstein row. -/
theorem endpointSecant_natDegree_le (α : ℝ) (n : ℕ) :
    (endpointSecant α n).natDegree ≤ n - 3 := by
  have hlin : (C (2 : ℝ) * X - 1).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hcomp : ((Q α n).comp (C 2 * X - 1)).natDegree ≤ n - 2 :=
    natDegree_comp_le.trans (by
      simpa only [mul_one] using Nat.mul_le_mul (Q_natDegree_le α n) hlin)
  unfold endpointSecant
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_divX_eq_natDegree_tsub_one]
  omega

/-- The real parts of the degree-`d) Bernstein coefficients certify nonnegativity
of a real polynomial on the entire closed unit interval. -/
theorem eval_nonneg_of_bernstein_coefficients {p : ℝ[X]} {d : ℕ}
    (hdeg : p.natDegree ≤ d)
    (hcoeff : ∀ i ≤ d, 0 ≤ (bernsteinCoefficient d i (p.map Complex.ofRealHom)).re)
    {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) : 0 ≤ p.eval y := by
  have h := congrArg (fun q : ℂ[X] => (q.eval (y : ℂ)).re)
    (bernstein_reconstruction (p.map Complex.ofRealHom) d (natDegree_map_le.trans hdeg))
  have hp : (eval (y : ℂ) (p.map Complex.ofRealHom)).re = p.eval y := by
    exact congrArg Complex.re (eval_map_apply (p := p) Complex.ofRealHom y)
  simp only [eval_finsetSum, Complex.re_sum, eval_mul, eval_C, hp] at h
  rw [← h]
  apply sum_nonneg
  intro i hi
  have hw : (bernsteinPolynomial ℂ d i).eval (y : ℂ) =
      ((d.choose i : ℝ) * y ^ i * (1 - y) ^ (d - i) : ℝ) := by
    simp [bernsteinPolynomial]
  have hnonneg : 0 ≤ (d.choose i : ℝ) * y ^ i * (1 - y) ^ (d - i) := by
    have hsub : 0 ≤ 1 - y := sub_nonneg.mpr hy₁
    positivity
  rw [hw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (hcoeff i (by simpa using hi)) hnonneg

/-- A Bernstein certificate for a polynomial consists of a nonnegative row or
certificates on both halves of the unit interval. -/
inductive BernsteinCertificate (d : ℕ) : ℝ[X] → Prop
  | row {p} (hcoeff : ∀ i ≤ d, 0 ≤ (bernsteinCoefficient d i (p.map Complex.ofRealHom)).re) :
      BernsteinCertificate d p
  | bisect {p}
      (left : BernsteinCertificate d (p.comp (C (1 / 2) * X)))
      (right : BernsteinCertificate d (p.comp (C (1 / 2) * (X + 1)))) :
      BernsteinCertificate d p

/-- A dyadic Bernstein certificate is sound on the closed interval, including
every shared subdivision endpoint. -/
theorem BernsteinCertificate.eval_nonneg {d : ℕ} {p : ℝ[X]}
    (certificate : BernsteinCertificate d p) (hdeg : p.natDegree ≤ d)
    {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) : 0 ≤ p.eval y := by
  induction certificate generalizing y with
  | row hcoeff => exact eval_nonneg_of_bernstein_coefficients hdeg hcoeff hy₀ hy₁
  | @bisect p _ _ leftIH rightIH =>
    have hleft : (C (1 / 2 : ℝ) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by simp)
    have hright : (C (1 / 2 : ℝ) * (X + 1)).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (by simp))
    by_cases hy : y ≤ 1 / 2
    · have hl := leftIH
        (natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hdeg hleft))
        (y := 2 * y) (by linarith) (by linarith)
      simpa [eval_comp, show (1 / 2 : ℝ) * (2 * y) = y by ring] using hl
    · have hr := rightIH
        (natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hdeg hright))
        (y := 2 * y - 1) (by linarith) (by linarith)
      simpa [eval_comp, show (1 / 2 : ℝ) * (2 * y - 1 + 1) = y by ring] using hr

/-- A Bernstein certificate for the secant implies the endpoint comparison. -/
theorem endpoint_minimum_of_bernstein {α x : ℝ} {n : ℕ}
    (certificate : BernsteinCertificate (n - 3) (endpointSecant α n))
    (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) : (Q α n).eval (-1) ≤ (Q α n).eval x := by
  let y := (x + 1) / 2
  have hy₀ : 0 ≤ y := by dsimp [y]; linarith
  have hy₁ : y ≤ 1 := by dsimp [y]; linarith
  have hx : 2 * y - 1 = x := by dsimp [y]; ring
  have he := endpoint_difference_eq α n y
  rw [hx] at he
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (by positivity)
    (certificate.eval_nonneg (endpointSecant_natDegree_le α n) hy₀ hy₁)

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
