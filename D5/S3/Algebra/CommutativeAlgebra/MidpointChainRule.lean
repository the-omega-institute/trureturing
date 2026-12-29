/- GID: D5/S3/Algebra/CommutativeAlgebra/MidpointChainRule
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/MidpointChainRule
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Over any commutative ring, the difference of a polynomial of degree at most two in any number of coordinates equals its derivative at the midpoint applied to the step, and for the cube of a coordinate four times the defect is the cube of the step. -/

module
prelude
public import OmegaMath.Calculus.MidpointChain

/-! Finite differences of coordinate polynomials and their derivatives at the midpoint.

A commutative ring is given by its operations `r` and a congruence relation `r.eqv` that plays the
part of equality and up to which the laws hold. A `CoordinatePolynomial A I` is built from constants
in `A` and coordinates indexed by `I` by sums and products, and its degree is the one read off from
this expression. `IsMidpoint r m x₀ x` says that `m + m = x₀ + x` in every coordinate, so the first
theorem needs no division by two.

The theorems apply proofs from `Omega.Calculus.CoordinatePolynomial` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule

open Omega Omega.Calculus

variable {A I : Type} {relation : A → A → Prop} {r : CommRingOps A relation}

/-- For a polynomial `F` of degree at most two and points with `m + m = x₀ + x`, the finite
difference `F(x) - F(x₀)` is the derivative of `F` at `m` applied to `x - x₀`. -/
theorem midpoint_chain_rule (law : r.Laws) {m x₀ x : I → A} (F : CoordinatePolynomial A I)
    (degree : Omega.Nat.le F.degree Omega.Nat.zero.succ.succ)
    (midpoint : CoordinatePolynomial.IsMidpoint r m x₀ x) :
    r.eqv (r.sub (F.value r x) (F.value r x₀))
      (F.derivative r m (fun i => r.sub (x i) (x₀ i))) :=
  CoordinatePolynomial.midpoint_chain_rule law F degree midpoint

/-- For the cube `F` of one coordinate and points with `m + m = x₀ + x`, four times the difference
between `F(x) - F(x₀)` and the derivative of `F` at `m` applied to `x - x₀` is the cube of the step
in that coordinate. The ring need not contain one half. -/
theorem midpoint_cube_defect (law : r.Laws) {m x₀ x : I → A} (i : I)
    (midpoint : CoordinatePolynomial.IsMidpoint r m x₀ x) :
    r.eqv
      (r.mul (r.mul r.two r.two)
        (r.sub
          (r.sub ((CoordinatePolynomial.cube i).value r x)
            ((CoordinatePolynomial.cube i).value r x₀))
          ((CoordinatePolynomial.cube i).derivative r m (fun j => r.sub (x j) (x₀ j)))))
      (r.mul (r.mul (r.sub (x i) (x₀ i)) (r.sub (x i) (x₀ i))) (r.sub (x i) (x₀ i))) :=
  CoordinatePolynomial.four_mul_cube_defect law i midpoint

end D5.S3.Algebra.CommutativeAlgebra.MidpointChainRule
