/- GID: D5/S3/Analysis/IntervalStreams/PolynomialZeros
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/PolynomialZeros
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Halving an interval [l, r] encloses a zero of a rational polynomial in nested rational intervals of width exactly (r-l)/2^k, and all enclosures inside an interval on which the derivative keeps one strict sign overlap. -/

module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.PolynomialRoot
public import OmegaMath.Arithmetic.RatioInterval.Sequence.QuadraticRoots

/-! Zeros of rational polynomials as sequences of rational intervals.

A polynomial is the list of its rational coefficients, constant term first. `bisect f I` starts
with `I` and keeps at every step the half in which `f` still changes its sign. `Rises f I` says
that `f` is at most zero at the lower end and at least zero at the upper end of `I`, and
`SignChange f I` that `f` or `-f` rises. The value zero belongs to both sides. No real number is
constructed: a zero is given by a sign change across every interval of a sequence.

`Pair t d S U` says that `S` and `U` are ordered intervals at or below and at or above `t/2`, and
that `x² - t x + d` falls through zero across `S` and rises through zero across `U`.

The theorems apply proofs from `Omega.RatioInterval.Sequence` and `Omega.RatioInterval.Quadratic` of
OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.PolynomialZeros

open Omega Omega.RatioInterval
open Omega.FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open Omega.RatioPolynomial (value horner derivativeAt)
open Omega.RatioInterval.Sequence (IsDyadic Nested bisect sample shift)

/-- Halving for a rational polynomial `p` with `p l ≤ 0 ≤ p r` and `l ≤ r`. The intervals are
ordered and nested, level `k` has width exactly `(r-l)/2^k`, `p` is at most zero at every lower end
and at least zero at every upper end, and the interval value of `p` contains zero at every level.
If `r - l ≤ 2^s`, the sequence read from level `s` on is at most `2^-k` wide. -/
theorem halving_encloses_zero (p : Omega.List FiniteRatio) {l r : FiniteRatio} (o : Le l r)
    (hl : Le (value p l) zero) (hr : Le zero (value p r)) :
    Omega.And
      (Omega.And
        (Omega.And (Sequence.Ordered (bisect (value p) ⟨l, r⟩)) (Nested (bisect (value p) ⟨l, r⟩)))
        (Omega.And
          (∀ k, Equivalent (bisect (value p) ⟨l, r⟩ k).width ((r.sub l).mul (dyadic k)))
          (Omega.And (∀ k, Rises (value p) (bisect (value p) ⟨l, r⟩ k))
            (∀ k, Mem zero (horner p (bisect (value p) ⟨l, r⟩ k))))))
      (∀ s, Le (r.sub l) (twoPow s) → IsDyadic (sample (shift s) (bisect (value p) ⟨l, r⟩))) :=
  Omega.And.intro (Sequence.polynomial_enclosure p o hl hr)
    (fun _ hs => Sequence.isDyadic_bisect (value p) (I := ⟨l, r⟩) o hs)

/-- The enclosures of a zero agree where the derivative of `p` has one strict sign at all rational
points of `K`. Two sequences of ordered intervals inside `K` across which `p` changes sign overlap
at every pair of levels. The interval value of the derivative on `K` may contain zero. -/
theorem zero_enclosures_overlap (p : Omega.List FiniteRatio) {K : RatioInterval}
    (h : Omega.Or (∀ z, Mem z K → Lt zero (derivativeAt Omega.Nat.one p z))
      (∀ z, Mem z K → Lt (derivativeAt Omega.Nat.one p z) zero))
    {I J : Omega.Nat → RatioInterval} (oI : Sequence.Ordered I) (oJ : Sequence.Ordered J)
    (iI : ∀ k, Inside (I k) K) (iJ : ∀ k, Inside (J k) K)
    (hI : ∀ k, SignChange (value p) (I k)) (hJ : ∀ k, SignChange (value p) (J k))
    (k m : Omega.Nat) : Overlap (I k) (J m) :=
  Sequence.enclosures_overlap_of_derivativeAt p h oI oJ iI iJ hI hJ k m

/-- A polynomial `x² - t x + d` changes sign across some rational interval exactly when its
discriminant `D = t² - 4 d` is at least zero. Then the halvings from `[(t-1-D)/2, t/2]` and from
`[t/2, (t+1+D)/2]` enclose the lower and the upper zero at every pair of levels. Both have width
`(1+D)/2^(k+1)`. The sum of two such enclosures overlaps `t` and their product overlaps `d`. -/
theorem quadratic_zeros (t d : FiniteRatio) :
    Omega.And
      (Omega.Iff (Le zero (Quadratic.discriminant t d))
        (Omega.Exists (SignChange (Quadratic.value t d))))
      (Omega.And
        (Le zero (Quadratic.discriminant t d) → ∀ k m,
          Quadratic.Pair t d (Quadratic.lowerRoot t d k) (Quadratic.upperRoot t d m))
        (Omega.And
          (∀ k, Omega.And
            (Equivalent (Quadratic.lowerRoot t d k).width
              ((one.add (Quadratic.discriminant t d)).half.mul (dyadic k)))
            (Equivalent (Quadratic.upperRoot t d k).width
              ((one.add (Quadratic.discriminant t d)).half.mul (dyadic k))))
          (∀ S U, Quadratic.Pair t d S U →
            Omega.And (Overlap (S.add U) (point t)) (Overlap (S.mul U) (point d))))) :=
  Omega.And.intro Quadratic.discriminant_nonneg_iff
    (Omega.And.intro (fun h k m => Quadratic.pair_roots h k m)
      (Omega.And.intro (Quadratic.width_roots t d)
        (fun _ _ h => Omega.And.intro h.overlap_add h.overlap_mul)))

/-- The two zeros separate exactly when the discriminant is not zero. From a level computed from the
starting widths and the discriminant on, the halvings of a pair of enclosures are apart at every
pair of levels exactly in this case. -/
theorem quadratic_zeros_separate_iff {t d : FiniteRatio} {S U : RatioInterval}
    (h : Quadratic.Pair t d S U) :
    Omega.Iff (Omega.Not (Equivalent (Quadratic.discriminant t d) zero))
      (∀ k m, Omega.Nat.le (Quadratic.separationLevel t d (S.width.add U.width)) k →
        Omega.Nat.le (Quadratic.separationLevel t d (S.width.add U.width)) m →
          Lt (bisect (fun x => (Quadratic.value t d x).neg) S k).upper
            (bisect (Quadratic.value t d) U m).lower) :=
  h.separated_iff

/-- Any two enclosures of the upper zero overlap, and any two enclosures of the lower zero. For the
upper zero these are ordered intervals at or above `t/2` across which `x² - t x + d` changes sign,
for the lower zero ordered intervals at or below `t/2`. A double zero is allowed. -/
theorem quadratic_enclosures_overlap (t d : FiniteRatio) (I J : RatioInterval)
    (oI : Ordered I) (oJ : Ordered J) (hI : SignChange (Quadratic.value t d) I)
    (hJ : SignChange (Quadratic.value t d) J) :
    Omega.And
      (Le t (I.lower.add I.lower) → Le t (J.lower.add J.lower) → Overlap I J)
      (Le (I.upper.add I.upper) t → Le (J.upper.add J.upper) t → Overlap I J) :=
  Omega.And.intro (fun aI aJ => Quadratic.overlap_above oI oJ aI aJ hI hJ)
    (fun bI bJ => Quadratic.overlap_below oI oJ bI bJ hI hJ)

end D5.S3.Analysis.IntervalStreams.PolynomialZeros
