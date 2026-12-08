/- GID: D5/S3/Analytic/Polynomial/CoordinateDerivative
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/CoordinateDerivative
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The analytic coordinate derivative is evaluation of the formal partial derivative. -/

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace D5.S3.Analytic.Polynomial.CoordinateDerivative

open MvPolynomial

noncomputable section

variable {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [DecidableEq σ]

private def slice (i : σ) (a : σ → 𝕜) : MvPolynomial σ 𝕜 →+* Polynomial 𝕜 :=
  eval₂Hom Polynomial.C fun j => if j = i then Polynomial.X else Polynomial.C (a j)

private theorem eval_slice (i : σ) (a : σ → 𝕜) (p : MvPolynomial σ 𝕜) (t : 𝕜) :
    (slice i a p).eval t = eval (Function.update a i t) p := by
  change Polynomial.evalRingHom t (slice i a p) = _
  rw [slice, MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id 𝕜 := by
    apply RingHom.ext
    intro r
    change (Polynomial.C r).eval t = r
    exact Polynomial.eval_C
  rw [hC]
  have hvals :
      (fun j : σ =>
        (if j = i then Polynomial.X else Polynomial.C (a j)).eval t) =
        Function.update a i t := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h, Function.update_of_ne]
  exact congrArg (fun v : σ → 𝕜 => eval v p) hvals

private theorem derivative_slice (i : σ) (a : σ → 𝕜) (p : MvPolynomial σ 𝕜) :
    (slice i a p).derivative = slice i a (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [pderiv_mul, map_mul, map_add, Polynomial.derivative_mul, hp]
    by_cases h : j = i
    · subst j
      simp [slice]
    · simp [slice, h, pderiv_X_of_ne h]

/-- Varying one coordinate differentiates polynomial evaluation by its formal partial. -/
theorem has_deriv_at_eval_update (p : MvPolynomial σ 𝕜) (a : σ → 𝕜) (i : σ) (t : 𝕜) :
    HasDerivAt (fun s => eval (Function.update a i s) p)
      (eval (Function.update a i t) (pderiv i p)) t := by
  simpa only [derivative_slice, eval_slice] using (slice i a p).hasDerivAt t

end

end D5.S3.Analytic.Polynomial.CoordinateDerivative
