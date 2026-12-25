/- GID: D5/S3/Analysis/IntervalStreams/RationalInverse
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/RationalInverse
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Away from zero, inverting a ratio-interval stream keeps and reflects its structure. -/

module
prelude
public import D5.S3.Analysis.IntervalStreams.RationalArithmetic
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Inverse

/-! Inverses of streams of closed intervals of exact finite ratios, level by level.

The theorems apply proofs from `Omega.RatioInterval` and `Omega.RatioInterval.Sequence` of
OmegaMath at each level.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.RationalInverse

open Omega
open Omega.FiniteRatio (Le Lt Equivalent zero one)
open D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open D5.S3.Analysis.IntervalStreams.RationalArithmetic

/-- Inverted intervals, level by level: the reciprocal of the upper endpoint, then of the lower
endpoint. The reciprocal of zero is zero. -/
def inv (I : Stream FiniteRatio) : Stream FiniteRatio :=
  ofLevels (fun k => RatioInterval.inv (level I k))

/-- At every level both endpoints are positive or both are negative. -/
def AvoidsZero (I : Stream FiniteRatio) : Prop :=
  ∀ k, RatioInterval.AvoidsZero (level I k)

/-- Laws of the inverse. The inverse of an ordered stream is ordered exactly when at each level the
endpoints have the same sign or both are zero. A stream times its inverse overlaps `1` exactly when
no interval is `[0, 0]`. Among streams that avoid zero, two overlap exactly when their inverses do,
and such a stream is ordered, nested or keeps its bounds exactly when its inverse does. -/
theorem inverse_laws :
    Omega.And
      (∀ I : Stream FiniteRatio,
        Omega.And
          (Ordered Le I → Omega.Iff (Ordered Le (inv I))
            (∀ k, Omega.Or (RatioInterval.AvoidsZero (level I k))
              (Omega.And (Equivalent (I.lower k) zero) (Equivalent (I.upper k) zero))))
          (Omega.Iff (Overlap Le (mul I (inv I)) (const one))
            (∀ k, Omega.Not
              (Omega.And (Equivalent (I.lower k) zero) (Equivalent (I.upper k) zero)))))
      (Omega.And
        (∀ I J : Stream FiniteRatio, AvoidsZero I → AvoidsZero J →
          Omega.Iff (Overlap Le (inv I) (inv J)) (Overlap Le I J))
        (∀ I : Stream FiniteRatio, AvoidsZero I →
          Omega.And (Omega.Iff (Ordered Le (inv I)) (Ordered Le I))
            (Omega.And (Omega.Iff (Nested Le (inv I)) (Nested Le I))
              (Omega.Iff (Keeps Le (inv I)) (Keeps Le I))))) :=
  Omega.And.intro
    (fun I => Omega.And.intro
      (fun o => Omega.Iff.intro
        (fun h k => (RatioInterval.ordered_inv_iff_of_ordered (I := level I k) (o k)).mp (h k))
        (fun h k => (RatioInterval.ordered_inv_iff_of_ordered (I := level I k) (o k)).mpr (h k)))
      (Omega.Iff.intro
        (fun h k => (RatioInterval.overlap_mul_inv_one_iff (level I k)).mp (h k))
        (fun h k => (RatioInterval.overlap_mul_inv_one_iff (level I k)).mpr (h k))))
    (Omega.And.intro
      (fun _ _ s t => Omega.Iff.intro
        (fun h k => (RatioInterval.overlap_inv_iff (s k) (t k)).mp (h k))
        (fun h k => (RatioInterval.overlap_inv_iff (s k) (t k)).mpr (h k)))
      (fun I s => Omega.And.intro
        (Omega.Iff.intro (fun h k => (RatioInterval.ordered_inv_iff (s k)).mp (h k))
          (fun h k => (RatioInterval.ordered_inv_iff (s k)).mpr (h k)))
        (Omega.And.intro
          (Omega.Iff.intro
            (fun h k m hm => (RatioInterval.inside_inv_iff (s m) (s k)).mp (h k m hm))
            (fun h k m hm => (RatioInterval.inside_inv_iff (s m) (s k)).mpr (h k m hm)))
          (RatioInterval.Sequence.keeps_inv_iff (I := level I) s))))

/-- A modulus of the inverse, when both endpoints have absolute value at least `δ` from level `N`
on. The endpoints may have different signs. -/
theorem inverse_modulus {I : Stream FiniteRatio} {μ : FiniteRatio → Nat} (hI : Modulus μ I)
    {δ : FiniteRatio} {N : Nat} (hδ : Lt zero δ)
    (hN : ∀ k, Omega.Nat.le N k →
      Omega.And (Le δ (I.lower k).abs) (Le δ (I.upper k).abs)) :
    Modulus (fun ε => Omega.Nat.max N (μ ((δ.mul δ).mul ε))) (inv I) :=
  RatioInterval.Sequence.modulus_inv (I := level I) hI hδ hN

end D5.S3.Analysis.IntervalStreams.RationalInverse
