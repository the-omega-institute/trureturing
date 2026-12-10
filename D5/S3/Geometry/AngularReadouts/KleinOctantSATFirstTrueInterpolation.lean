/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueInterpolation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Evaluate the same pinned file at the consecutive rational nodes zero through the block count. A fixed rational linear combination recovers the weighted model sum over any commutative rational algebra. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCoefficient
import Mathlib.LinearAlgebra.Lagrange

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueInterpolation
open Finset Polynomial Complexity.SAT KleinOctantSATFirstTrueCoefficient KleinOctantSATFirstTrueTable
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATClauseFreeVariables (Var)
open scoped Classical
set_option autoImplicit false

def multiplier {k : ℕ} (j : Fin (k+1)) : ℚ :=
  (∏ h ∈ univ.erase j, ((j.val : ℚ) - h.val))⁻¹

theorem powers {k d : ℕ} (hd : d ≤ k) :
    (∑ j : Fin (k+1), multiplier j * (j.val : ℚ)^d) = if k=d then 1 else 0 := by
  let pts (j : Fin (k+1)) : ℚ := j.val
  have inj : Function.Injective pts := fun _ _ h => Fin.ext (Nat.cast_injective h)
  have deg : (X^d : ℚ[X]).degree < ↑(univ : Finset (Fin (k+1))).card := by
    apply degree_le_natDegree.trans_lt
    exact WithBot.coe_lt_coe.mpr (by simpa using Nat.lt_succ_of_le hd)
  have h := Lagrange.coeff_eq_sum inj.injOn deg
  simpa [pts,coeff_X_pow,multiplier,div_eq_inv_mul] using h.symm

variable {R : Type} [CommRing R] [Algebra ℚ R]
theorem recover {k : ℕ} (p : R[X]) (h : p.natDegree ≤ k) : p.coeff k =
    ∑ j : Fin (k+1), algebraMap ℚ R (multiplier j) * p.eval (j.val : R) := by
  have node_sum (d : ℕ) (hd : d ≤ k) :
      (∑ j : Fin (k+1), algebraMap ℚ R (multiplier j) * (j.val : R)^d) =
      if k=d then 1 else 0 := by
    simpa only [map_sum,map_mul,map_pow,map_natCast,apply_ite,map_one,map_zero] using
      congrArg (algebraMap ℚ R) (powers hd)
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le h),Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ d ∈ range (k+1), if k=d then p.coeff d else 0
  · simp
  · apply sum_congr rfl
    intro d hd
    have reorder (j : Fin (k+1)) : algebraMap ℚ R (multiplier j) * (p.coeff d * (j.val : R)^d) =
        p.coeff d * (algebraMap ℚ R (multiplier j) * (j.val : R)^d) := by ring
    simp_rw [reorder]
    rw [←mul_sum,node_sum d (by simpa using hd)]
    split_ifs <;> simp

variable (f : CNF) (w : Var f → Bool → R)
omit [Algebra ℚ R] in
theorem eval_curve (z : R) : (curve f w).eval z =
    face f (fun i => localWeight f w i * z) := by
  simp only [curve,KleinOctantSATFirstTrueCoefficient.expand,eval_finsetSum,eval_prod,apply_ite,eval_mul,eval_C,eval_X,eval_one]

theorem readout : (∑ a : Sat f, ∏ v, w v (a.val v)) =
    ∑ j : Fin (quota f+1), algebraMap ℚ R (multiplier j) *
      face f (fun i => localWeight f w i * (j.val : R)) := by
  rw [←coefficient,recover _ (degree_bound f w)]
  simp_rw [eval_curve]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueInterpolation
