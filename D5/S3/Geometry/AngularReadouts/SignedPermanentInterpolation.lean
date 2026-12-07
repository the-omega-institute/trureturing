/- GID: D5/S3/Geometry/AngularReadouts/SignedPermanentInterpolation
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SignedPermanentInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational signed permanent is an explicit linear combination of nonnegative permanent samples at consecutive integers, with degree bounded by the matrix dimension. -/
import D5.S3.Geometry.AngularReadouts.MarkedPermanentComparison
import Mathlib.LinearAlgebra.Lagrange

namespace D5.S3.Geometry.AngularReadouts.SignedPermanentInterpolation
open Finset Polynomial
set_option autoImplicit false
variable {n : ℕ}

noncomputable def entry (x : ℚ) : ℚ[X] := if x < 0 then C (-x)*X else C x
noncomputable def sample (A : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) := Matrix.of (fun i j => (entry (A i j)).eval t)
noncomputable def curve (A : Matrix (Fin n) (Fin n) ℚ) := (Matrix.of (fun i j => entry (A i j))).permanent

theorem sample_nonneg (A : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) (ht : 0 ≤ t) (i j : Fin n) :
    0 ≤ sample A t i j := by
  by_cases h : A i j < 0
  · simpa [sample,entry,h] using mul_nonneg (neg_nonneg.mpr h.le) ht
  · simpa [sample,entry,h] using le_of_not_gt h

theorem source (A : Matrix (Fin n) (Fin n) ℚ) : sample A (-1) = A := by
  ext i j
  by_cases h : A i j < 0 <;> simp [sample,entry,h]

theorem evaluate (A : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) :
    (curve A).eval t = (sample A t).permanent := by
  simp [curve,sample,Matrix.permanent,Polynomial.eval_finsetSum,Polynomial.eval_prod]

theorem curve_degree (A : Matrix (Fin n) (Fin n) ℚ) : (curve A).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro p _
  apply (natDegree_prod_le _ _).trans
  have bd (j : Fin n) : (entry (A (p j) j)).natDegree ≤ 1 := by
    unfold entry
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
    · simp
  simpa using Finset.sum_le_sum (s := univ) (fun j _ => bd j)

def node (j : Fin (n+1)) : ℚ := (j.val : ℚ)
noncomputable def coefficient (j : Fin (n+1)) : ℚ := (Lagrange.basis univ node j).eval (-1)

/-- Interpolation at -1 on the nodes 0 through n, for any curve of degree at most n. -/
theorem at_neg_one (P : ℚ[X]) (bound : P.natDegree ≤ n) :
    P.eval (-1) = ∑ j : Fin (n+1), coefficient j * P.eval (node j) := by
  have inj : Function.Injective (@node n) := fun i j h => Fin.ext (Nat.cast_injective h)
  have hdeg : P.degree < ↑(univ : Finset (Fin (n+1))).card := by
    apply degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    simpa using Nat.lt_succ_of_le bound
  have eq := congrArg (Polynomial.eval (-1)) (Lagrange.eq_interpolate inj.injOn hdeg)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,coefficient,mul_comm] using eq

/-- All samples have nonnegative entries; their signed coefficients depend only on n. -/
theorem expansion (A : Matrix (Fin n) (Fin n) ℚ) :
    A.permanent = ∑ j : Fin (n+1), coefficient j * (sample A (node j)).permanent := by
  simpa only [evaluate,source] using at_neg_one (curve A) (curve_degree A)

end D5.S3.Geometry.AngularReadouts.SignedPermanentInterpolation
