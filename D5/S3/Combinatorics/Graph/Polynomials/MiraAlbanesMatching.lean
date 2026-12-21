/- GID: D5/S3/Combinatorics/Graph/Polynomials/MiraAlbanesMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/MiraAlbanesMatching
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The uniform matching determinant average at s = I has only real roots. -/

import D5.S3.Combinatorics.Graph.Polynomials.AllMapMatchingPolynomial
import D5.S3.Combinatorics.Graph.Polynomials.MatchingLabelLimit

open scoped BigOperators Polynomial Topology Classical
open Filter
open D5.S3.Combinatorics.Graph.Polynomials.AllMapMatchingPolynomial
open D5.S3.Combinatorics.Graph.Polynomials.MatchingLabelLimit
open D5.S3.Combinatorics.Graph.Polynomials.GroupedDeterminant

namespace D5.S3.Combinatorics.Graph.Polynomials.MiraAlbanesMatching

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem mapSign_eq_comparisonMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (f : V → Fin k) : mapSign G f = comparisonMatrix G f := by
  ext u v
  by_cases h : G.Adj u v <;> simp [mapSign, signEntry, comparisonMatrix, h]

/-- A finite approximant from the block proof evaluates to the average in the limit proof. -/
theorem allMapPoly_eval_eq_finiteLabelAverage [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (x : ℂ) :
    (allMapPoly G (m + 1)).eval x = finiteLabelAverage G m x := by
  rw [allMapPoly_eval, allMapEval, finiteLabelAverage, div_eq_mul_inv, mul_comm]
  simp only [matchingEval, Matrix.scalar_apply, mapSign_eq_comparisonMatrix]

/-- Equation (13) gives the constant average one on the graph with no vertices. -/
theorem paperAverage_empty [IsEmpty V] (G : SimpleGraph V) (x : ℂ) :
    (∑ e : V ≃ Fin (Fintype.card V), (paperMatrix G x e).det) /
        (Fintype.card V).factorial = 1 := by
  have hcard := Fintype.card_equiv (Fintype.equivFin V)
  let _ : IsEmpty (Fin (Fintype.card V)) :=
    Fintype.card_eq_zero_iff.mp (by simp)
  simp only [Matrix.det_isEmpty, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hcard]
  simp

/-- Mira–Albanés, Conjecture 6.6. Every zero of the average of the determinants
in equation (13), at `s = I` and `w₁ = x`, is real. -/
theorem result (G : SimpleGraph V) (x : ℂ)
    (hx : (∑ e : V ≃ Fin (Fintype.card V), (paperMatrix G x e).det) /
          (Fintype.card V).factorial = 0) : x.im = 0 := by
  classical
  have hshape (m : ℕ) :=
    allMapPoly_monic_natDegree G (Nat.succ_pos m)
  have hlimit (z : ℂ) :
      Tendsto (fun m : ℕ => (allMapPoly G (m + 1)).eval z) atTop
        (𝓝 ((bijectiveLabelPolynomial G).eval z)) := by
    simpa only [allMapPoly_eval_eq_finiteLabelAverage,
      eval_bijectiveLabelPolynomial_eq_paperAverage] using tendsto_paperMatrix_average G z
  exact limit_real_rooted_of_eval_tendsto
    (fun m => (hshape m).1) (fun m => (hshape m).2)
    (fun m => allMapPoly_real_rooted G (Nat.succ_pos m)) hlimit x
    ((eval_bijectiveLabelPolynomial_eq_paperAverage G x).trans hx)

end D5.S3.Combinatorics.Graph.Polynomials.MiraAlbanesMatching
