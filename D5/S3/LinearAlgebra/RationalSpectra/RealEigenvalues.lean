/- GID: D5/S3/LinearAlgebra/RationalSpectra/RealEigenvalues
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/RationalSpectra/RealEigenvalues
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: All real eigenvalues of a square matrix with rational entries, isolated in computed rational intervals, with their eigenvectors, and the characteristic polynomial over every commutative ring. -/

module
prelude
public import OmegaMath.Algebra.Determinant.CayleyHamilton
public import OmegaMath.Algebra.Determinant.PrincipalMinor
public import OmegaMath.Arithmetic.RootIsolation.ApproximateEigenvector
public import OmegaMath.Arithmetic.RootIsolation.Cubic
public import OmegaMath.Arithmetic.RootIsolation.EigenvalueSum

/-! Real eigenvalues of rational matrices of every size.

The entries of a matrix `m` of size `n` are `m i j` for indices below `n`. `charpoly r n m` is the
determinant of `X 1 - m` over the polynomials with coefficients in the commutative ring `r`, as the
list of its coefficients, constant coefficient first.

A real number is an ordered nested sequence of rational intervals `x` of width at most `2^-k` at
level `k`. `IsEigenvalue n m x` says that `x` is a real root of the characteristic polynomial of the
rational matrix `m`. `eigenvalueIntervals n m` is a computed list of rational intervals, and
`eigenvalueIn n m I` is the sequence found by bisection in the interval `I` of this list.
`repeatedRoots` lists the computed real roots, each repeated by its computed multiplicity.

The theorems apply proofs from `Omega.Determinant`, `Omega.RationalMatrix`, `Omega.RatioPolynomial`
and `Omega.RationalMat3` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues

open Omega Omega.RationalMatrix Omega.RatioPolynomial
open Omega.CoeffList (coeff)
open Omega.Determinant (IsEigenvector charpoly det matrixPower removedSum residual)
open Omega.FiniteRatio (Le Lt one zero)
open Omega.RatioInterval (Inside Mem point)
open Omega.RatioInterval.Cubic (Triple monic)
open Omega.RatioInterval.Sequence (IsDyadic Overlap)
open Omega.RatioInterval.Sequence.RealNumber (Equal ofRatio ring)

/-- The coefficients of the characteristic polynomial over a commutative ring. For a matrix of size
`n` the coefficient of degree `n` is one. For a matrix of size `l + k` the coefficient of degree `k`
is `(-1)^l` times the sum of the determinants of all matrices that remain when `k` indices are
removed, each with its row and its column. -/
theorem characteristic_coefficients {A : Type} {relation : A → A → Prop}
    {r : CommRingOps A relation} (law : r.Laws) (m : Omega.Nat → Omega.Nat → A) :
    Omega.And
      (∀ n, r.eqv (coeff r.toCommSemiringOps (charpoly r n m) n) r.one)
      (∀ l k, r.eqv (coeff r.toCommSemiringOps (charpoly r (l.add k) m) k)
        (r.mul (r.toCommSemiringOps.pow (r.neg r.one) l)
          (removedSum r (l.add k) Omega.Nat.zero k m))) :=
  Omega.And.intro (fun n => Determinant.coeff_charpoly_size law n m)
    (fun l k => Determinant.coeff_charpoly_eq_removedSum law l k m)

/-- The theorem of Cayley and Hamilton over a commutative ring. With the coefficients `c 0, …, c n`
of the characteristic polynomial of a matrix `m` of size `n`, every entry of the matrix
`c 0 * 1 + c 1 * m + … + c n * m ^ n` is zero. -/
theorem cayley_hamilton {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation}
    (law : r.Laws) (n : Omega.Nat) (m : Omega.Nat → Omega.Nat → A) {i j : Omega.Nat}
    (hi : Omega.Nat.lt i n) (hj : Omega.Nat.lt j n) :
    r.eqv (r.toCommSemiringOps.sum (fun k => r.mul
      (coeff r.toCommSemiringOps (charpoly r n m) k) (matrixPower r n m k i j)) n.succ) r.zero :=
  Determinant.cayley_hamilton law n m hi hj

/-- All real eigenvalues of a rational matrix, symmetric or not. The computed list has at most `n`
intervals, each strictly to the left of all later ones, and the separable part of the characteristic
polynomial changes its sign strictly across each of them. Bisection in an interval gives a real
eigenvalue inside it, and every real eigenvalue that meets the interval at all levels equals this
one. Every real eigenvalue equals the one of exactly one interval of the list. -/
theorem all_real_eigenvalues_isolated (n : Omega.Nat) (m : Omega.Nat → Omega.Nat → FiniteRatio) :
    Omega.And (Omega.Nat.le (eigenvalueIntervals n m).length n)
      (Omega.And (Ascending (eigenvalueIntervals n m))
        (Omega.And
          (∀ I, Omega.List.Mem I (eigenvalueIntervals n m) →
            Omega.And (Omega.And (Lt I.lower I.upper)
                (StrictSignChange (value (separablePart (charpoly rationalRing n m))) I))
              (Omega.And (Omega.And (IsEigenvalue n m (eigenvalueIn n m I))
                  (∀ k, Inside (eigenvalueIn n m I k) I))
                (∀ x, IsEigenvalue n m x → (∀ k, RatioInterval.Overlap (x k) I) →
                  Overlap x (eigenvalueIn n m I))))
          (∀ x, IsEigenvalue n m x → Omega.Exists (fun I =>
            Omega.And (Omega.List.Mem I (eigenvalueIntervals n m))
              (Omega.And (Overlap x (eigenvalueIn n m I))
                (∀ J, Omega.List.Mem J (eigenvalueIntervals n m) →
                  Overlap x (eigenvalueIn n m J) → Omega.Eq J I)))))) :=
  eigenvalueIntervals_spec n m

/-- Real eigenvalues and eigenvectors. A real number `x` is an eigenvalue of a rational matrix
exactly when the matrix has an eigenvector for `x` whose entries are values at `x` of polynomials
with rational coefficients. If `x` equals a rational number `y`, this is so exactly when the matrix
has an eigenvector with rational entries for `y`. -/
theorem eigenvalue_iff_eigenvector (n : Omega.Nat) (m : Omega.Nat → Omega.Nat → FiniteRatio)
    {x : Omega.Nat → RatioInterval} (hx : IsDyadic x) :
    Omega.And
      (Omega.Iff (IsEigenvalue n m x) (Omega.Exists (IsRealEigenvector n m x)))
      (∀ {y : FiniteRatio}, Overlap x (fun _ => point y) →
        Omega.Iff (IsEigenvalue n m x) (Omega.Exists (IsEigenvector rationalRing n m y))) :=
  Omega.And.intro (isEigenvalue_iff_eigenvector n m hx)
    (fun h => isEigenvalue_iff_of_overlap n m hx h)

/-- Real eigenvalues by approximate eigenvectors with rational entries. A real number `x` is an
eigenvalue of a rational matrix `m` of size `n` exactly when for every rational `ε > 0` every
interval of `x` contains a rational `y` with a rational vector `w` such that some entry of `w` has
absolute value at least one and all entries of `m w - y w` have absolute value at most `ε`. -/
theorem eigenvalue_iff_approximate_eigenvectors (n : Omega.Nat)
    (m : Omega.Nat → Omega.Nat → FiniteRatio) {x : Omega.Nat → RatioInterval} (hx : IsDyadic x) :
    Omega.Iff (IsEigenvalue n m x)
      (∀ ε, Lt zero ε → ∀ k, Omega.Exists (fun y => Omega.And (Mem y (x k))
        (Omega.Exists (fun w : Omega.Nat → FiniteRatio =>
          Omega.And (Omega.Exists (fun j => Omega.And (Omega.Nat.lt j n) (Le one (w j).abs)))
            (∀ i, Omega.Nat.lt i n → Le (residual rationalRing n m y w i).abs ε))))) :=
  isEigenvalue_iff_approximate n m hx

/-- Trace and determinant. Let the multiplicities of the computed real eigenvalues of a rational
matrix add up to its size. Then the sum of these eigenvalues, each times its multiplicity, is the
trace, and the product of these eigenvalues, each repeated by its multiplicity, is the determinant.
The sum is stated for sizes at least one. -/
theorem trace_and_determinant (m : Omega.Nat → Omega.Nat → FiniteRatio) :
    Omega.And
      (∀ n : Omega.Nat,
        Omega.Eq (total (multiplicity (charpoly rationalRing n.succ m))
          (realRoots (charpoly rationalRing n.succ m) (charpoly_ne_zero n.succ m))) n.succ →
        Equal (CoeffList.weightedSum ring
            (rootsWithMultiplicity (charpoly rationalRing n.succ m) (charpoly_ne_zero n.succ m)))
          (ofRatio (RangeMatrix.trace rationalRing n.succ m)))
      (∀ n : Omega.Nat,
        Omega.Eq (total (multiplicity (charpoly rationalRing n m))
          (realRoots (charpoly rationalRing n m) (charpoly_ne_zero n m))) n →
        Equal (CoeffList.memberProduct ring
            (repeatedRoots (charpoly rationalRing n m) (charpoly_ne_zero n m)))
          (ofRatio (det rationalRing n m))) :=
  Omega.And.intro (fun n all => weightedSum_eigenvalues n m all)
    (fun n all => memberProduct_eigenvalues n m all)

/-- Three isolating intervals are found whenever they exist. The computed list of the real roots of
`x³ - t x² + e x - d` has length three exactly when there are three intervals, one strictly after
the other, across which the cubic rises, falls and rises through zero. For a rational matrix of size
three whose computed list has the three members `I`, `J` and `K`, these intervals isolate the
eigenvalues in this sense. -/
theorem three_isolating_intervals_found :
    Omega.And
      (∀ {t e d : FiniteRatio},
        Omega.Iff
          (Omega.Eq (realRoots (monic t e d) (monic_ne_zero t e d)).length
            Omega.Nat.zero.succ.succ.succ)
          (Omega.Exists (fun I => Omega.Exists (fun J => Omega.Exists (Triple t e d I J)))))
      (∀ {A : RationalMat3} {I J K : RatioInterval},
        Omega.Eq (realRoots A.characteristic (monic_ne_zero A.trace A.minors A.det))
          (Omega.List.cons I (Omega.List.cons J (Omega.List.cons K Omega.List.nil))) →
        A.Isolates I J K) :=
  Omega.And.intro length_realRoots_eq_three_iff (fun h => RationalMat3.isolates_of_realRoots h)

end D5.S3.LinearAlgebra.RationalSpectra.RealEigenvalues
