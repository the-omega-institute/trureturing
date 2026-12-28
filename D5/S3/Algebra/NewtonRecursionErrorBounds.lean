/- GID: D5/S3/Algebra/NewtonRecursionErrorBounds
   generality: G
   mirror-B: D5/B/S3/Algebra/NewtonRecursionErrorBounds
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The coefficients and values that the recursion of Newton gives for reported power sums have error bounds computed from the report, and these bounds are attained in every degree. -/

module
prelude
public import OmegaMath.Algebra.BigOperators.NewtonErrorBounds

/-! Error bounds for the recursion of Newton from power sums to coefficients.

`Newton d p c` says that `c 0 = 1` and `k c k = -(p 0 c (k-1) + … + p (k-1) c 0)` for `1 ≤ k ≤ d`.
So `c 0, …, c d` are the coefficients, leading one first, of the monic polynomial whose roots have
the power sums `p 0, …, p (d-1)` of the orders `1, …, d`. `Bounded x b` says that `x ≤ b` and
`-x ≤ b`. The numbers `e i` bound the errors of the reported power sums `q i`.

`Majorant d e B` says that `B 0 = 1` and `k B k ≥ e 0 B (k-1) + … + e (k-1) B 0` for `1 ≤ k ≤ d`.
Equality is allowed, and so is rounding up. The error bound of the coefficient with index `k` is
`coefficientBound B m k = B 1 m (k-1) + … + B k m 0`, where `m` bounds the computed coefficients.

All numbers are integers. A rational report is covered after multiplying every power sum of order
`k` (the term with index `k-1`), every coefficient with index `k` and their bounds by the `k`-th
power of a common denominator, and the points `x` and `y` by that denominator.

The theorems apply proofs from `Omega.NewtonErrorBounds` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.NewtonRecursionErrorBounds

open Omega
open Omega.NewtonErrorBounds
open Omega.Convolution (conv weighted)

/-- Let `h` be computed by the recursion from reported power sums `q`, and let `c` belong to the
true power sums `p`. If the errors `p i - q i` are bounded by `e i` and the computed coefficients
by `m i`, every coefficient error `c k - h k` with `k ≤ d` is bounded by `coefficientBound B m k`.
The bound uses only the report and the declared errors. -/
theorem coefficient_error_bound (d : Omega.Nat) (p q c h e B m : Omega.Nat → Omega.Int)
    (exact : Newton d p c) (computed : Newton d q h) (majorant : Majorant d e B)
    (error : ∀ i, Omega.Nat.lt i d → Bounded ((p i).sub (q i)) (e i))
    (size : ∀ i, Omega.Nat.lt i d → Bounded (h i) (m i)) :
    ∀ k, Omega.Nat.le k d → Bounded ((c k).sub (h k)) (coefficientBound B m k) :=
  fun k hk => coefficient_error d p q c h e B m exact computed majorant error size k hk

/-- Under the same assumptions the error of the value at a point `x` with `|x| ≤ y` is bounded by
the value at `y` of the polynomial whose coefficients are the coefficient bounds. -/
theorem value_error_bound (d : Omega.Nat) (p q c h e B m : Omega.Nat → Omega.Int)
    (exact : Newton d p c) (computed : Newton d q h) (majorant : Majorant d e B)
    (error : ∀ i, Omega.Nat.lt i d → Bounded ((p i).sub (q i)) (e i))
    (size : ∀ i, Omega.Nat.lt i d → Bounded (h i) (m i)) (x y : Omega.Int) (hx : Bounded x y) :
    Bounded ((evaluate c x d).sub (evaluate h x d)) (evaluate (coefficientBound B m) y d) :=
  value_error d p q c h e B m exact computed majorant error size x y hx

/-- The first two coefficient bounds, when the recursion for `B` holds with equality. They are
`e 0` and `m 1 e 0 + B 2` with `2 B 2 = e 0 ^ 2 + e 1`. The square of the first error belongs to
the bound. -/
theorem first_two_bounds (e B m : Omega.Nat → Omega.Int) (first : Omega.Eq (B 0) Omega.Int.one)
    (leading : Omega.Eq (m 0) Omega.Int.one) (one : Omega.Eq (weighted B 0) (conv e B 0))
    (two : Omega.Eq (weighted B 1) (conv e B 1)) :
    Omega.And (Omega.Eq (coefficientBound B m 1) (e 0))
      (Omega.And (Omega.Eq (coefficientBound B m 2) (((m 1).mul (e 0)).add (B 2)))
        (Omega.Eq ((Omega.Int.ofNat 2).mul (B 2)) (((e 0).mul (e 0)).add (e 1)))) :=
  first_bounds e B m first leading one two

/-- The bounds are attained in every degree. Let `B` satisfy its recursion with equality. Then `B`
is the sequence of coefficients for the power sums `-e`, the sequence `1, 0, 0, …` belongs to the
report zero, and for this pair every coefficient error is equal to its bound. If all `e i` are
nonnegative, this pair satisfies the assumptions of `coefficient_error_bound`, so the bounds cannot
be lowered. -/
theorem coefficient_bounds_attained (d : Omega.Nat) (e B : Omega.Nat → Omega.Int)
    (first : Omega.Eq (B 0) Omega.Int.one)
    (exact : ∀ k, Omega.Nat.lt k d → Omega.Eq (weighted B k) (conv e B k)) :
    Omega.And (Newton d (fun i => (e i).neg) B)
      (Omega.And (Newton d (fun _ => Omega.Int.zero) unit)
        (∀ k, Omega.Eq ((B k).sub (unit k)) (coefficientBound B unit k))) :=
  bounds_attained d e B first exact

end D5.S3.Algebra.NewtonRecursionErrorBounds
