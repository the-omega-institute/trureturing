/- GID: D5/S3/LinearAlgebra/Matrix/DeterminantErrorBounds
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/DeterminantErrorBounds
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: An error matrix changes an integer determinant by at most the product of the column bounds with errors minus the product without them. -/

module
prelude
public import OmegaMath.Algebra.Determinant.Perturbation

/-! The change of an integer determinant under errors in all entries.

`columnSum n m j` is the sum of the absolute values of the first `n` entries in column `j` of `m`,
and `Bounded x b` says that `x ≤ b` and `-x ≤ b`. Both sides of the bound are homogeneous of the
same degree in the entries, so a rational matrix is covered after clearing a common denominator.

The theorems apply proofs from `Omega.Determinant` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.DeterminantErrorBounds

open Omega
open Omega.Determinant
open Omega.NewtonErrorBounds (Bounded)

/-- Let `s j` bound the column sum of `m` and `t j` the column sum of the errors `e`. The
determinant of `m` has absolute value at most the product of all `s j`, and the determinant of
`m + e` differs from it by at most the product of all `s j + t j` minus the product of all `s j`.
All mixed terms of the errors are included. -/
theorem determinant_error_bound (n : Omega.Nat) (m e : Omega.Nat → Omega.Nat → Omega.Int)
    (s t : Omega.Nat → Omega.Int) (hs : ∀ j, (columnSum n m j).le (s j))
    (ht : ∀ j, (columnSum n e j).le (t j)) :
    Omega.And (Bounded (det intRing n m) (productFrom intRing n 0 s))
      (Bounded
        ((det intRing n (fun i j => (m i j).add (e i j))).sub (det intRing n m))
        ((productFrom intRing n 0 (fun j => (s j).add (t j))).sub (productFrom intRing n 0 s))) :=
  det_perturbation_of_le n m e s t hs ht

/-- A certificate that a determinant is not zero. If the absolute value of the determinant of `m`
exceeds the error bound, the determinant of `m + e` is not zero for any errors `e` whose column
sums are at most `t j`. -/
theorem determinant_nonzero_of_error_bound (n : Omega.Nat)
    (m e : Omega.Nat → Omega.Nat → Omega.Int) (s t : Omega.Nat → Omega.Int)
    (hs : ∀ j, (columnSum n m j).le (s j)) (ht : ∀ j, (columnSum n e j).le (t j))
    (large : Omega.Not (Bounded (det intRing n m)
      ((productFrom intRing n 0 (fun j => (s j).add (t j))).sub
        (productFrom intRing n 0 s)))) :
    Omega.Not (Omega.Eq (det intRing n (fun i j => (m i j).add (e i j))) Omega.Int.zero) :=
  det_ne_zero_of_perturbation n m e s t hs ht large

end D5.S3.LinearAlgebra.Matrix.DeterminantErrorBounds
