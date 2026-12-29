/- GID: D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/WeightedGramDeterminants
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Determinants of matrices of quotients 1/(x+y), and of weighted sums of products of quotients 1/(p-z), are products of weights and differences divided by all denominators, over every commutative ring. -/

module
prelude
public import OmegaMath.Algebra.Determinant.Product

/-! Determinants of matrices of quotients over any commutative ring.

A commutative ring is given by its operations `r` and a congruence relation `r.eqv` that plays the
part of equality. `det r n m` is the determinant of the `n` by `n` array `m`. `differences r n a f`
is the product of `f k - f j` over `a ≤ j < k < a+n`, and `grid r n m a c f` is the product of `f i
j` over `a ≤ i < a+n` and `c ≤ j < c+m`. Empty products are one. A quotient `1/s` is given by an
element `u` with `u s = 1`, so no field is needed. The equations are stated after multiplication by
the denominators.

The theorems apply proofs from `Omega.Determinant` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants

open Omega
open Omega.Determinant

variable {A : Type} {relation : A → A → Prop}

/-- The determinant of the matrix with the entries `1/(x i + y j)`, for `i, j < n`, times the
product of all `x i + y j`, is the product of `(x k - x j)(y k - y j)` over `j < k < n`. The sums
must be invertible. The numbers `x i` and the numbers `y j` may repeat. -/
theorem quotient_matrix_determinant (r : CommRingOps A relation) (law : r.Laws) (n : Omega.Nat)
    (x y : Omega.Nat → A) (u : Omega.Nat → Omega.Nat → A)
    (unit : ∀ i j, r.eqv (r.mul (u i j) (r.add (x i) (y j))) r.one) :
    r.eqv (r.mul (det r n u) (grid r n n 0 0 (fun i j => r.add (x i) (y j))))
      (r.mul (differences r n 0 x) (differences r n 0 y)) :=
  det_cauchy r law n x y u unit

/-- The matrix with the entries `∑ b i j * w j * b' k j` over `n` points `j`. If it has `n` rows,
its determinant is the product of the weights, the determinant of `b` and that of the transpose of
`b'`. If it has more than `n` rows, its determinant is zero. -/
theorem weighted_gram_determinant (r : CommRingOps A relation) (law : r.Laws) (n : Omega.Nat)
    (b b' : Omega.Nat → Omega.Nat → A) (w : Omega.Nat → A) :
    Omega.And
      (r.eqv
        (det r n (fun i k => sumFrom r n 0 (fun j => r.mul (r.mul (b i j) (w j)) (b' k j))))
        (r.mul (r.mul (productFrom r n 0 w) (det r n b)) (det r n (fun j k => b' k j))))
      (∀ m : Omega.Nat, Omega.Nat.lt n m → r.eqv
        (det r m (fun i k => sumFrom r n 0 (fun j => r.mul (r.mul (b i j) (w j)) (b' k j))))
        r.zero) :=
  Omega.And.intro (det_weighted_gram r law n b b' w)
    (fun m h => Omega.Eq.subst
      (motive := fun k => r.eqv
        (det r k (fun i k => sumFrom r n 0 (fun j => r.mul (r.mul (b i j) (w j)) (b' k j))))
        r.zero)
      ((Omega.Nat.succ_add (m.sub n.succ) n).trans (Omega.Nat.sub_add_cancel h))
      (det_weighted_gram_of_few r law (m.sub n.succ) n b b' w))

/-- The reading of the weighted points `p j` at a point `z` is the sum of `w j / (p j - z)`. The sum
of `w j / ((p j - z)(p j - z'))`, multiplied by `z - z'`, is the difference of the readings at `z`
and at `z'`. -/
theorem weighted_quotients_divided_difference (r : CommRingOps A relation) (law : r.Laws)
    (n : Omega.Nat) (p w : Omega.Nat → A) (z z' : A) (u u' : Omega.Nat → A)
    (unit : ∀ j, r.eqv (r.mul (u j) (r.sub (p j) z)) r.one)
    (unit' : ∀ j, r.eqv (r.mul (u' j) (r.sub (p j) z')) r.one) :
    r.eqv
      (r.mul (sumFrom r n 0 (fun j => r.mul (r.mul (u j) (w j)) (u' j))) (r.sub z z'))
      (r.sub (sumFrom r n 0 (fun j => r.mul (u j) (w j)))
        (sumFrom r n 0 (fun j => r.mul (u' j) (w j)))) :=
  divided_difference r law n 0 p w z z' u u' unit unit'

/-- Let `b i j` and `b' i j` be one for `i = 0`, and otherwise `1/(p j - z i)` and `1/(p j - z' i)`.
The matrix `G` with the `n+1` rows and columns `∑ b i j * w j * b' k j`, summed over the `n+1`
points `j`, consists of the total weight, the readings at the points `z i` and `z' i` and their
divided differences. Its determinant times all denominators is the product of the weights, of the
squared differences of the points `p`, and of the differences of `z 1, …, z n` and of
`z' 1, …, z' n`. For `n = 0` it is the total weight. -/
theorem bordered_weighted_determinant (r : CommRingOps A relation) (law : r.Laws) (n : Omega.Nat)
    (p w z z' : Omega.Nat → A) (u u' : Omega.Nat → Omega.Nat → A)
    (unit : ∀ i j, r.eqv (r.mul (u i j) (r.sub (p j) (z i))) r.one)
    (unit' : ∀ i j, r.eqv (r.mul (u' i j) (r.sub (p j) (z' i))) r.one) :
    r.eqv
      (r.mul
        (det r n.succ (fun i k => sumFrom r n.succ 0 (fun j =>
          r.mul (r.mul (bordered r u i j) (w j)) (bordered r u' k j))))
        (r.mul (grid r n n.succ 1 0 (fun i j => r.sub (p j) (z i)))
          (grid r n n.succ 1 0 (fun i j => r.sub (p j) (z' i)))))
      (r.mul (productFrom r n.succ 0 w) (r.mul (r.square (differences r n.succ 0 p))
        (r.mul (differences r n 1 z) (differences r n 1 z')))) :=
  det_weighted_products r law n p w z z' u u' unit unit'

end D5.S3.LinearAlgebra.Matrix.WeightedGramDeterminants
