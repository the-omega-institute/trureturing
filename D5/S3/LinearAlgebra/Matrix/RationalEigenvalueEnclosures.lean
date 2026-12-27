/- GID: D5/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/RationalEigenvalueEnclosures
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Halving encloses the two eigenvalues of a rational matrix of size two with nonnegative discriminant, and the three eigenvalues of a matrix of size three with supplied isolating intervals, and the sums and products overlap the trace and the determinant. -/

module
prelude
public import OmegaMath.Matrix.RationalMat2.Eigenvalues
public import OmegaMath.Matrix.RationalMat3

/-! Eigenvalues of small rational matrices as sequences of rational intervals.

A matrix `A` of size two has the entries `a b` in the first and `c d` in the second row. An
enclosure of an eigenvalue is a sequence of rational intervals across which the characteristic
polynomial changes its sign. No real number is constructed. Two intervals overlap when neither lies
strictly on one side of the other.

For a symmetric `A` of size two, `upperEigenvalue A` halves `[max a d, max a d + |b|]` and
`lowerEigenvalue A` halves `[min a d - |b|, min a d]`. For a matrix of size three the isolating
intervals are supplied and are not computed here.

The theorems apply proofs from `Omega.RationalMat2` and `Omega.RationalMat3` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures

open Omega
open Omega.FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open Omega.RatioInterval (Mem Ordered Overlap Inside SignChange point)
open Omega.RatioInterval.Quadratic (upperRoot lowerRoot)
open Omega.RatioInterval.Sequence (IsDyadic sample shift)

/-- A rational number is an eigenvalue of `A`, with a rational eigenvector that is not zero, exactly
when it is a zero of the characteristic polynomial. This polynomial changes sign across some
rational interval exactly when its discriminant is at least zero. A symmetric matrix always
satisfies this condition. -/
theorem eigenvalue_criteria (A : RationalMat2) :
    Omega.And
      (∀ x, Omega.Iff (Omega.Exists (fun v => Omega.Exists (RationalMat2.IsEigenvector A x v)))
        (Equivalent (RatioPolynomial.value A.characteristic x) zero))
      (Omega.And
        (Omega.Iff (Le zero A.disc)
          (Omega.Exists (SignChange (RatioPolynomial.value A.characteristic))))
        (A.Symmetric → Le zero A.disc)) :=
  Omega.And.intro A.eigenvalue_iff
    (Omega.And.intro RationalMat2.disc_nonneg_iff RationalMat2.disc_nonneg_of_symmetric)

/-- For every matrix of size two with nonnegative discriminant, symmetric or not, two sequences
enclose the two eigenvalues. At every pair of levels the interval values of the characteristic
polynomial contain zero, the sum of the two intervals overlaps the trace and their product overlaps
the determinant. The lower interval ends at or below half the trace and the polynomial falls through
zero across it. The upper interval begins at or above half the trace and the polynomial rises
through zero across it. At level `k` both have width `(1+D)/2^(k+1)` for the discriminant `D`. -/
theorem eigenvalue_enclosures {A : RationalMat2} (h : Le zero A.disc) (k m : Omega.Nat) :
    Omega.And
      (Omega.And
        (Mem zero (RatioPolynomial.horner A.characteristic (lowerRoot A.trace A.det k)))
        (Mem zero (RatioPolynomial.horner A.characteristic (upperRoot A.trace A.det m))))
      (Omega.And
        (Omega.And
          (Overlap ((lowerRoot A.trace A.det k).add (upperRoot A.trace A.det m)) (point A.trace))
          (Overlap ((lowerRoot A.trace A.det k).mul (upperRoot A.trace A.det m)) (point A.det)))
        (Omega.And
          (RatioInterval.Quadratic.Pair A.trace A.det (lowerRoot A.trace A.det k)
            (upperRoot A.trace A.det m))
          (Omega.And
            (Equivalent (lowerRoot A.trace A.det k).width
              ((one.add A.disc).half.mul (dyadic k)))
            (Equivalent (upperRoot A.trace A.det m).width
              ((one.add A.disc).half.mul (dyadic m)))))) :=
  Omega.And.intro (RationalMat2.zero_mem_characteristic_roots h k m)
    (Omega.And.intro (RationalMat2.trace_det_overlap h k m)
      (Omega.And.intro (RatioInterval.Quadratic.pair_roots h k m)
        (Omega.And.intro (RatioInterval.Quadratic.width_roots A.trace A.det k).left
          (RatioInterval.Quadratic.width_roots A.trace A.det m).right)))

/-- Points of an enclosure are approximate eigenvalues. Let the characteristic polynomial change
sign across an ordered interval `I` inside `K`, and let `x` be a rational point of `I`. If `b ≠ 0`,
the vector `(1, (x-a)/b)` satisfies the first equation of `A v = x v` exactly and the second one
with an error of at most the slope bound on `K` times the width of `I`, divided by `|b|`. If `c ≠
0`, the vector `((x-d)/c, 1)` has the corresponding property with the two coordinates of the matrix
and of the vector exchanged. If `b = c = 0`, the vectors `(1, 0)` and `(0, 1)` are eigenvectors for
`a` and `d`. -/
theorem approximate_eigenvectors (A : RationalMat2) :
    Omega.And
      (∀ {I K : RatioInterval}, Ordered I → Inside I K →
        SignChange (RatioPolynomial.value A.characteristic) I → ∀ {x : FiniteRatio}, Mem x I →
          Omega.And
            (Omega.Not (Equivalent A.b zero) →
              Omega.And
                (Equivalent (((A.a.mul one).add (A.b.mul ((x.sub A.a).mul A.b.inv))).sub
                  (x.mul one)) zero)
                (Le (((A.c.mul one).add (A.d.mul ((x.sub A.a).mul A.b.inv))).sub
                    (x.mul ((x.sub A.a).mul A.b.inv))).abs
                  (((RatioPolynomial.slopeBound A.characteristic K).mul I.width.abs).mul
                    A.b.abs.inv)))
            (Omega.Not (Equivalent A.c zero) →
              Omega.And
                (Equivalent (((A.d.mul one).add (A.c.mul ((x.sub A.d).mul A.c.inv))).sub
                  (x.mul one)) zero)
                (Le (((A.b.mul one).add (A.a.mul ((x.sub A.d).mul A.c.inv))).sub
                    (x.mul ((x.sub A.d).mul A.c.inv))).abs
                  (((RatioPolynomial.slopeBound A.exchanged.characteristic K).mul
                    I.width.abs).mul A.c.abs.inv))))
      (Equivalent A.b zero → Equivalent A.c zero →
        Omega.And (RationalMat2.IsEigenvector A A.a one zero)
          (RationalMat2.IsEigenvector A A.d zero one)) :=
  Omega.And.intro
    (fun o i h _ hx => Omega.And.intro (fun hb => A.approximate_eigenvector_first hb o i h hx)
      (fun hc => A.approximate_eigenvector_second hc o i h hx))
    A.eigenvectors_of_diagonal

/-- A symmetric matrix of size two. The halvings that start from its entries enclose the two
eigenvalues. Their sum overlaps the trace and their product overlaps the determinant at every pair
of levels, level `k` has width `|b|/2^k`, and if `|b| ≤ 2^s` the sequences read from level `s` on
are ordered, nested and at most `2^-k` wide. They overlap the enclosures for general matrices. -/
theorem symmetric_eigenvalue_enclosures {A : RationalMat2} (h : A.Symmetric) :
    Omega.And
      (∀ k m, Omega.And
        (RatioInterval.Quadratic.Pair A.trace A.det (A.lowerEigenvalue k) (A.upperEigenvalue m))
        (Omega.And
          (Overlap ((A.lowerEigenvalue k).add (A.upperEigenvalue m)) (point A.trace))
          (Overlap ((A.lowerEigenvalue k).mul (A.upperEigenvalue m)) (point A.det))))
      (Omega.And
        (∀ k, Omega.And (Equivalent (A.lowerEigenvalue k).width (A.b.abs.mul (dyadic k)))
          (Equivalent (A.upperEigenvalue k).width (A.b.abs.mul (dyadic k))))
        (Omega.And
          (∀ s, Le A.b.abs (twoPow s) →
            Omega.And (IsDyadic (sample (shift s) A.lowerEigenvalue))
              (IsDyadic (sample (shift s) A.upperEigenvalue)))
          (∀ k m, Omega.And (Overlap (A.lowerEigenvalue k) (lowerRoot A.trace A.det m))
            (Overlap (A.upperEigenvalue k) (upperRoot A.trace A.det m))))) :=
  Omega.And.intro (RationalMat2.symmetric_trace_det h)
    (Omega.And.intro A.width_eigenvalues
      (Omega.And.intro (fun _ hs => RationalMat2.isDyadic_eigenvalues h hs)
        (RationalMat2.symmetric_overlap_roots h)))

/-- The gap between the two eigenvalues of a symmetric matrix of size two. At all pairs of levels
from one on the two enclosures are at least the greater of `|a-d|` and `|b|` apart. They are apart
at all these levels exactly when the discriminant is not zero. -/
theorem symmetric_eigenvalue_gap {A : RationalMat2} (h : A.Symmetric) :
    Omega.And
      (∀ {k m}, Omega.Nat.le Omega.Nat.one k → Omega.Nat.le Omega.Nat.one m →
        Le (FiniteRatio.max (A.a.sub A.d).abs A.b.abs)
          ((A.upperEigenvalue m).lower.sub (A.lowerEigenvalue k).upper))
      (Omega.Iff (Omega.Not (Equivalent A.disc zero))
        (∀ k m, Omega.Nat.le Omega.Nat.one k → Omega.Nat.le Omega.Nat.one m →
          Lt (A.lowerEigenvalue k).upper (A.upperEigenvalue m).lower)) :=
  Omega.And.intro (fun hk hm => RationalMat2.symmetric_gap h hk hm)
    (RationalMat2.symmetric_separated_iff h)

/-- A matrix of size three with three supplied intervals, one after the other, across which its
characteristic polynomial rises, falls and rises through zero. The three halvings keep this
property at every triple of levels. The sum of the three intervals overlaps the trace, the sum of
their pairwise products overlaps the sum of the principal minors of size two, and their product
overlaps the determinant. If the supplied intervals are at most `2^s` wide, the sequences read from
level `s` on are ordered, nested and at most `2^-k` wide. The matrix need not be symmetric, and a
repeated eigenvalue is not covered. -/
theorem three_isolated_eigenvalues {A : RationalMat3} {I J K : RatioInterval}
    (h : A.Isolates I J K) :
    Omega.And
      (∀ i j k, Omega.And
        (A.Isolates (A.risingEigenvalue I i) (A.fallingEigenvalue J j) (A.risingEigenvalue K k))
        (Omega.And
          (Omega.And
            (Overlap (((A.risingEigenvalue I i).add (A.fallingEigenvalue J j)).add
              (A.risingEigenvalue K k)) (point A.trace))
            (Overlap (((A.risingEigenvalue I i).mul (A.fallingEigenvalue J j)).mul
              (A.risingEigenvalue K k)) (point A.det)))
          (Overlap
            ((((A.risingEigenvalue I i).mul (A.fallingEigenvalue J j)).add
              ((A.risingEigenvalue I i).mul (A.risingEigenvalue K k))).add
              ((A.fallingEigenvalue J j).mul (A.risingEigenvalue K k))) (point A.minors))))
      (∀ s, Le I.width (twoPow s) → Le J.width (twoPow s) → Le K.width (twoPow s) →
        Omega.And (IsDyadic (sample (shift s) (A.risingEigenvalue I)))
          (Omega.And (IsDyadic (sample (shift s) (A.fallingEigenvalue J)))
            (IsDyadic (sample (shift s) (A.risingEigenvalue K))))) :=
  Omega.And.intro
    (fun i j k => Omega.And.intro (RationalMat3.trace_det_overlap h i j k).left
      (Omega.And.intro (RationalMat3.trace_det_overlap h i j k).right
        (RationalMat3.minors_overlap h i j k)))
    (fun _ hI hJ hK => RationalMat3.isDyadic_eigenvalues h hI hJ hK)

end D5.S3.LinearAlgebra.Matrix.RationalEigenvalueEnclosures
