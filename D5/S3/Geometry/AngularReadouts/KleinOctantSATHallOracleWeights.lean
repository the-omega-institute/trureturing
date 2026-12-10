/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallOracleWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallOracleWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each outer interpolation multiplier is an explicit ratio of integers with polynomial bit lengths. Its numerator is one coefficient of a product of linear integer polynomials and its denominator is a product of distinct nonzero node differences. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleWeights
set_option autoImplicit false

open Finset Polynomial KleinOctantSATHallSieveInterpolation
variable {m : ℕ}
noncomputable def nodeProduct (S : Finset (Fin (m+1))) : ℤ[X] := ∏ i ∈ S,(X-C (i.val:ℤ))
def divisor (j : Fin (m+1)) : ℤ := ∏ i ∈ univ.erase j,((j.val:ℤ)-i.val)

theorem numerator_bound (S : Finset (Fin (m+1))) (r : ℕ) :
    ((nodeProduct S).coeff r).natAbs≤(m+1)^S.card := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty =>
    by_cases eq : r=0 <;> simp [nodeProduct,eq,coeff_one]
  | @insert i S fresh ih =>
    rw [nodeProduct,prod_insert fresh,show (∏ a ∈ S,(X-C (a.val:ℤ)))=nodeProduct S by rfl,
      sub_mul,coeff_sub,coeff_C_mul,card_insert_of_notMem fresh,pow_succ]
    have a : ((X*nodeProduct S).coeff r).natAbs≤(m+1)^S.card := by
      cases r with
      | zero => simp
      | succ r => simpa using ih r
    have b := Nat.mul_le_mul (show i.val ≤ m by omega) (ih r)
    have c := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add a (show
      ((i.val:ℤ)*(nodeProduct S).coeff r).natAbs ≤ m*(m+1)^S.card by simpa [Int.natAbs_mul] using b))
    linarith only [c]

theorem denominator (j : Fin (m+1)) : divisor j≠0 ∧ (divisor j).natAbs≤(2*(m+1))^m := by
  constructor
  · apply prod_ne_zero_iff.mpr
    intro i hi ne
    exact (mem_erase.mp hi).1 (Fin.ext (by omega))
  · rw [divisor,show (∏ i ∈ univ.erase j,((j.val:ℤ)-i.val)).natAbs =
        ∏ i ∈ univ.erase j,((j.val:ℤ)-i.val).natAbs from map_prod Int.natAbsHom _ _]
    have each (i : Fin (m+1)) : ((j.val:ℤ)-i.val).natAbs≤2*(m+1) :=
      (Int.natAbs_sub_le _ _).trans (by simp; omega)
    simpa using Finset.prod_le_prod (s:=univ.erase j) (fun i _ => each i)

theorem scaled_basis (j : Fin (m+1)) :
    C (divisor j:ℚ)*Lagrange.basis univ SignedPermanentInterpolation.node j =
      (nodeProduct (univ.erase j)).map (Int.castRingHom ℚ) := by
  classical
  rw [divisor,Int.cast_prod,map_prod,Lagrange.basis,←prod_mul_distrib,nodeProduct,Polynomial.map_prod]
  apply prod_congr rfl
  intro i hi
  have distinct : (j.val:ℚ)-i.val≠0 := by
    intro h
    exact (mem_erase.mp hi).1 (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h).symm))
  simp only [Lagrange.basisDivisor,SignedPermanentInterpolation.node,Int.cast_sub,Int.cast_natCast,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,←mul_assoc,←map_mul]
  rw [mul_inv_cancel₀ distinct,map_one,one_mul]

theorem weight_ratio {n : ℕ} (j : Fin (n*n+1)) :
    (divisor j:ℚ)*multiplier j=(((nodeProduct (univ.erase j)).coeff n:ℤ):ℚ) := by
  simpa [multiplier,coeff_C_mul,coeff_map] using congrArg (fun p : ℚ[X] => p.coeff n) (scaled_basis j)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleWeights
