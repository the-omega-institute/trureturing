/- GID: D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticLogCertificates
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/OrthostochasticLogCertificates
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two residual orthostochastic charts are excluded by exact positive-product Farkas certificates. -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticLogCertificates

private theorem log_pair_lt {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * b < c * d) :
    Real.log a + Real.log b < Real.log c + Real.log d := by
  have h' := Real.log_lt_log (mul_pos ha hb) h
  simpa only [Real.log_mul (ne_of_gt ha) (ne_of_gt hb),
    Real.log_mul (ne_of_gt hc) (ne_of_gt hd)] using h'

private theorem log_four_eq {a b c d e f g h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (heq : a * b * c * d = e * f * g * h) :
    Real.log a + Real.log b + Real.log c + Real.log d =
      Real.log e + Real.log f + Real.log g + Real.log h := by
  have hh' := congrArg Real.log heq
  rw [Real.log_mul (ne_of_gt (mul_pos (mul_pos ha hb) hc)) (ne_of_gt hd),
      Real.log_mul (ne_of_gt (mul_pos ha hb)) (ne_of_gt hc),
      Real.log_mul (ne_of_gt ha) (ne_of_gt hb),
      Real.log_mul (ne_of_gt (mul_pos (mul_pos he hf) hg)) (ne_of_gt hh),
      Real.log_mul (ne_of_gt (mul_pos he hf)) (ne_of_gt hg),
      Real.log_mul (ne_of_gt he) (ne_of_gt hf)] at hh'
  exact hh'

private theorem log_pair_eq {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * b = c * d) :
    Real.log a + Real.log b = Real.log c + Real.log d := by
  have h' := congrArg Real.log h
  simpa only [Real.log_mul (ne_of_gt ha) (ne_of_gt hb),
    Real.log_mul (ne_of_gt hc) (ne_of_gt hd)] using h'

/-- The exact equality-span identity for the residual 22-defect chart.
The five strict-comparison forms have integer weights 1,2,2,1,1;
their sum is the sum of two literal complementary rectangle forms. -/
theorem mixed22_log_span (L : Matrix (Fin 4) (Fin 4) ℝ) :
    (L 0 2 + L 1 2 - L 0 0 - L 1 0) +
      2 * (L 2 2 + L 3 2 - L 2 0 - L 3 0) +
      2 * (L 0 2 + L 0 3 - L 2 2 - L 2 3) +
      (L 0 1 + L 3 1 - L 0 3 - L 3 3) +
      (L 0 0 + L 3 0 - L 0 2 - L 3 2) =
    (L 0 2 + L 0 3 + L 1 2 + L 1 3 -
      (L 2 0 + L 2 3 + L 3 0 + L 3 3)) +
    (L 0 1 + L 0 2 + L 3 1 + L 3 2 -
      (L 1 0 + L 1 3 + L 2 0 + L 2 3)) := by
  ring

/-- The exact equality-span identity for the residual 24-defect chart.
All six strict-comparison forms have unit weight, and their sum is the negative
of the literal equal-product row-pair form. -/
theorem mixed24_log_span (L : Matrix (Fin 4) (Fin 4) ℝ) :
    (L 3 0 + L 3 3 - L 0 0 - L 0 3) +
      (L 0 3 + L 3 3 - L 0 0 - L 3 0) +
      (L 2 1 + L 3 1 - L 2 2 - L 3 2) +
      (L 2 1 + L 2 3 - L 3 1 - L 3 3) +
      (L 0 0 + L 2 0 - L 0 1 - L 2 1) +
      (L 0 0 + L 0 1 - L 2 0 - L 2 1) =
    -(L 2 2 + L 3 2 - L 2 3 - L 3 3) := by
  ring

/-- No actual positive four-by-four magnitude matrix realizes residual
support 14208178089, gauge 222's five product comparisons and two
complementary-rectangle equalities. No log comparison is assumed. -/
theorem mixed22_positive_products_impossible
    (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hp : ∀ i j, 0 < X i j)
    (h1 : X 0 0 * X 1 0 < X 0 2 * X 1 2)
    (h2 : X 2 0 * X 3 0 < X 2 2 * X 3 2)
    (h3 : X 2 2 * X 2 3 < X 0 2 * X 0 3)
    (h4 : X 0 3 * X 3 3 < X 0 1 * X 3 1)
    (h5 : X 0 2 * X 3 2 < X 0 0 * X 3 0)
    (e1 : X 0 2 * X 0 3 * X 1 2 * X 1 3 =
      X 2 0 * X 2 3 * X 3 0 * X 3 3)
    (e2 : X 0 1 * X 0 2 * X 3 1 * X 3 2 =
      X 1 0 * X 1 3 * X 2 0 * X 2 3) : False := by
  have l1 := log_pair_lt (hp 0 0) (hp 1 0) (hp 0 2) (hp 1 2) h1
  have l2 := log_pair_lt (hp 2 0) (hp 3 0) (hp 2 2) (hp 3 2) h2
  have l3 := log_pair_lt (hp 2 2) (hp 2 3) (hp 0 2) (hp 0 3) h3
  have l4 := log_pair_lt (hp 0 3) (hp 3 3) (hp 0 1) (hp 3 1) h4
  have l5 := log_pair_lt (hp 0 2) (hp 3 2) (hp 0 0) (hp 3 0) h5
  have q1 := log_four_eq (hp 0 2) (hp 0 3) (hp 1 2) (hp 1 3)
    (hp 2 0) (hp 2 3) (hp 3 0) (hp 3 3) e1
  have q2 := log_four_eq (hp 0 1) (hp 0 2) (hp 3 1) (hp 3 2)
    (hp 1 0) (hp 1 3) (hp 2 0) (hp 2 3) e2
  have hs := mixed22_log_span (fun i j => Real.log (X i j))
  linarith only [l1,l2,l3,l4,l5,q1,q2,hs]

/-- No actual positive four-by-four magnitude matrix realizes residual
support 14224702893, gauge 427's six product comparisons and one literal
equal-product row-pair equality. -/
theorem mixed24_positive_products_impossible
    (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hp : ∀ i j, 0 < X i j)
    (h1 : X 0 0 * X 0 3 < X 3 0 * X 3 3)
    (h2 : X 0 0 * X 3 0 < X 0 3 * X 3 3)
    (h3 : X 2 2 * X 3 2 < X 2 1 * X 3 1)
    (h4 : X 3 1 * X 3 3 < X 2 1 * X 2 3)
    (h5 : X 0 1 * X 2 1 < X 0 0 * X 2 0)
    (h6 : X 2 0 * X 2 1 < X 0 0 * X 0 1)
    (e : X 2 2 * X 3 2 = X 2 3 * X 3 3) : False := by
  have l1 := log_pair_lt (hp 0 0) (hp 0 3) (hp 3 0) (hp 3 3) h1
  have l2 := log_pair_lt (hp 0 0) (hp 3 0) (hp 0 3) (hp 3 3) h2
  have l3 := log_pair_lt (hp 2 2) (hp 3 2) (hp 2 1) (hp 3 1) h3
  have l4 := log_pair_lt (hp 3 1) (hp 3 3) (hp 2 1) (hp 2 3) h4
  have l5 := log_pair_lt (hp 0 1) (hp 2 1) (hp 0 0) (hp 2 0) h5
  have l6 := log_pair_lt (hp 2 0) (hp 2 1) (hp 0 0) (hp 0 1) h6
  have q := log_pair_eq (hp 2 2) (hp 3 2) (hp 2 3) (hp 3 3) e
  have hs := mixed24_log_span (fun i j => Real.log (X i j))
  linarith only [l1,l2,l3,l4,l5,l6,q,hs]

#print axioms mixed22_log_span
#print axioms mixed24_log_span
#print axioms mixed22_positive_products_impossible
#print axioms mixed24_positive_products_impossible

end D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticLogCertificates
