/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFixedCollisionInterpolation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFixedCollisionInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construct the omitted-factor interpolation coefficients for any prescribed nonnegative queries, and prove that their last coefficient has the sign needed for a signed first-row collision. -/
import D5.S3.Geometry.AngularReadouts.SignedPermanentInterpolation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCollisionInterpolation
open Finset Polynomial
open SignedPermanentInterpolation (node)
set_option autoImplicit false
variable {d : ℕ}

noncomputable def factor (j : Fin (d+1)) : ℚ[X] := Lagrange.nodal (univ.erase j) node
noncomputable def target (t : Fin (d+1) → ℚ) : ℚ[X] := Lagrange.nodal univ (fun i => -(1+t i))
noncomputable def residual (t : Fin (d+1) → ℚ) := target t-(X+1)*factor (Fin.last d)
noncomputable def coeff (t : Fin (d+1) → ℚ) (j : Fin (d+1)) :=
  (residual t).eval (node j)/(factor j).eval (node j)

private theorem inj : Function.Injective (@node d) := fun _ _ h => Fin.ext (Nat.cast_injective h)
private theorem unit_factor (j : Fin (d+1)) : (factor j).eval (node j)≠0 :=
  Lagrange.eval_nodal_not_at_node (fun _ h e => (mem_erase.mp h).1 (inj e).symm)

private theorem low (t : Fin (d+1) → ℚ) : (residual t).degree<(univ : Finset (Fin (d+1))).card := by
  let last := Fin.last d
  have prod : (X+(1:ℚ[X]))*factor last=Lagrange.nodal univ (fun i => if i=last then -1 else node i) := by
    rw [Lagrange.nodal,←mul_prod_erase _ _ (mem_univ last)]
    simp only [ite_true,map_neg,map_one,sub_neg_eq_add]
    congr 1
    unfold factor Lagrange.nodal
    apply prod_congr rfl
    intro i hi
    rw [ite_eq_right (mem_erase.mp hi).1]
  unfold residual
  rw [prod]
  simpa only [target,Lagrange.degree_nodal] using Polynomial.degree_sub_lt_left
    (p:=target t) (q:=Lagrange.nodal univ (fun i => if i=last then -1 else node i))
    (by simp [target]) Lagrange.nodal_ne_zero
    (Lagrange.nodal_monic.leadingCoeff.trans Lagrange.nodal_monic.leadingCoeff.symm)

theorem expansion (t : Fin (d+1) → ℚ) :
    residual t=∑ j, C (coeff t j)*factor j := by
  have e := Lagrange.eq_interpolate inj.injOn (low t)
  rw [e,Lagrange.interpolate_apply]
  apply sum_congr rfl
  intro j _
  have scale : C ((factor j).eval (node j))*Lagrange.basis univ node j=factor j := by
    rw [factor,Lagrange.eval_nodal,Lagrange.basis,Lagrange.nodal,map_prod,←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have nz : node j-node i≠0 := sub_ne_zero.mpr (fun h => (mem_erase.mp hi).1 (inj h).symm)
    rw [Lagrange.basisDivisor,←mul_assoc,←map_mul,mul_inv_cancel₀ nz,map_one,one_mul]
  rw [←scale]
  rw [←mul_assoc,←map_mul,coeff,div_mul_cancel₀ _ (unit_factor j)]

theorem last_nonnegative (t : Fin (d+1) → ℚ) (ht : ∀ i, 0≤t i) : 0≤coeff t (Fin.last d) := by
  let j := Fin.last d
  have pos : 0<(factor j).eval (node j) := by
    rw [factor,Lagrange.eval_nodal]
    apply prod_pos
    intro i hi
    apply sub_pos.mpr
    change (i.val:ℚ)<(d:ℚ)
    exact_mod_cast (show i.val<d by
      have ne := (mem_erase.mp hi).1
      have h : i.val≠d := fun e => ne (Fin.ext e)
      omega)
  apply div_nonneg _ pos.le
  simp only [residual,eval_sub,eval_mul,eval_add,eval_X,eval_one,sub_nonneg]
  rw [target,Lagrange.eval_nodal,←mul_prod_erase _ _ (mem_univ j),factor,Lagrange.eval_nodal]
  apply mul_le_mul
  · have h := ht j; linarith
  · apply prod_le_prod₀
    · intro i _; apply sub_nonneg.mpr; change (i.val:ℚ)≤(d:ℚ); exact_mod_cast Nat.le_of_lt_succ i.isLt
    · intro i _; have h := ht i; have z : 0≤node i := Nat.cast_nonneg _; linarith
  · apply prod_nonneg
    intro i _; apply sub_nonneg.mpr; change (i.val:ℚ)≤(d:ℚ); exact_mod_cast Nat.le_of_lt_succ i.isLt
  · have h := ht j; have z : 0≤node j := Nat.cast_nonneg _; linarith

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCollisionInterpolation
