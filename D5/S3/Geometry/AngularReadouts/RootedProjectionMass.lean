/- GID: D5/S3/Geometry/AngularReadouts/RootedProjectionMass
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RootedProjectionMass
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At the all-ones matrix every rooted board has twice the target mass. Any exact substitution into its rational polynomial has at least one image taking a value below one there. -/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import D5.S3.Geometry.AngularReadouts.BicliqueRootedPermanent

namespace D5.S3.Geometry.AngularReadouts.RootedProjectionMass
open StarQuotientWeights BicliqueRootedSAT ThreeLiteralPositiveRook MvPolynomial
set_option autoImplicit false

theorem below_one (d : ℕ) (σ : UnitBicliqueWindows.Vertex (Vars d+Count d+9) (Count d*6+9) × Fin 9 →
     MvPolynomial (Fin d × Fin d) ℚ)
    (exactImage : aeval σ (StarResiduePolynomial.polynomial (rowsFor (formula d))) =
      (Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))).permanent) :
    ∃ v, MvPolynomial.eval (fun _ => (1:ℚ)) (σ v) < 1 := by
  classical
  by_contra! lower
  let atOne := MvPolynomial.eval (fun _ : Fin d × Fin d => (1:ℚ))
  have mass := congrArg atOne exactImage
  simp only [StarResiduePolynomial.polynomial,map_sum,map_prod,aeval_X,atOne,Matrix.permanent,Matrix.of_apply,
    eval_X,Finset.prod_const_one,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_one] at mass
  have bound : (Fintype.card (Original (rowsFor (formula d))) : ℚ) ≤
      ∑ c : Original (rowsFor (formula d)), ∏ i, atOne (σ (i,c.val i)) := by
    calc
      _ = ∑ _c : Original (rowsFor (formula d)), (1:ℚ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun (c : Original (rowsFor (formula d))) _ => Finset.one_le_prod₀ (fun i _ => lower (i,c.val i))
  rw [count,model_count] at bound
  change _ ≤ ∑ c : Original (rowsFor (formula d)), ∏ i, MvPolynomial.eval _ (σ (i,c.val i)) at bound
  rw [mass] at bound
  have positive := Nat.factorial_pos d
  norm_cast at bound
  omega

end D5.S3.Geometry.AngularReadouts.RootedProjectionMass
