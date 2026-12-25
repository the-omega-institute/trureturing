/- GID: D5/S3/Analysis/IntervalStreams/RationalArithmetic
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/RationalArithmetic
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Interval-stream sums, negatives and products over exact ratios: laws, bounds, moduli. -/

module
prelude
public import D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
public import OmegaMath.Arithmetic.RatioInterval.Range
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Bounds
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Moduli
public import OmegaInit.Data.Nat.MinMax

/-! Arithmetic of streams of closed intervals of exact finite ratios, level by level.

The theorems apply proofs from `Omega.RatioInterval` and `Omega.RatioInterval.Sequence` of
OmegaMath at each level.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.RationalArithmetic

open Omega
open Omega.FiniteRatio (Le Lt Equivalent zero one)
open D5.S3.Analysis.IntervalStreams.LevelwiseOverlap

/-- The interval of a stream at level `k`. -/
def level (I : Stream FiniteRatio) (k : Nat) : RatioInterval := ⟨I.lower k, I.upper k⟩

/-- The stream with the given interval at each level. -/
def ofLevels (f : Nat → RatioInterval) : Stream FiniteRatio :=
  ⟨fun k => (f k).lower, fun k => (f k).upper⟩

/-- The stream all of whose intervals are `[c, c]`. -/
def const (c : FiniteRatio) : Stream FiniteRatio := ofLevels (fun _ => RatioInterval.point c)

/-- Sums of intervals, level by level. -/
def add (I J : Stream FiniteRatio) : Stream FiniteRatio :=
  ofLevels (fun k => RatioInterval.add (level I k) (level J k))

/-- Reflected intervals, level by level. -/
def neg (I : Stream FiniteRatio) : Stream FiniteRatio :=
  ofLevels (fun k => RatioInterval.neg (level I k))

/-- Products of intervals, level by level: from the least to the greatest of the four endpoint
products. -/
def mul (I J : Stream FiniteRatio) : Stream FiniteRatio :=
  ofLevels (fun k => RatioInterval.mul (level I k) (level J k))

/-- The two streams have equal endpoints at every level, as ratios. -/
def Same (I J : Stream FiniteRatio) : Prop :=
  ∀ k, RatioInterval.Same (level I k) (level J k)

/-- The upper endpoint minus the lower endpoint. -/
def width (I : Stream FiniteRatio) (k : Nat) : FiniteRatio := RatioInterval.width (level I k)

/-- The larger absolute value of the two endpoints. -/
def magnitude (I : Stream FiniteRatio) (k : Nat) : FiniteRatio :=
  RatioInterval.magnitude (level I k)

/-- From level `μ ε` on, the width is at most `ε` in absolute value. -/
def Modulus (μ : FiniteRatio → Nat) (I : Stream FiniteRatio) : Prop :=
  ∀ ε, Lt zero ε → ∀ k, Omega.Nat.le (μ ε) k → Le (width I k).abs ε

/-- Overlap is a congruence for sums and products of streams, and two streams overlap exactly when
their negatives do. The endpoints need not be in order. -/
theorem overlap_congruence :
    Omega.And
      (∀ I J : Stream FiniteRatio, Omega.Iff (Overlap Le (neg I) (neg J)) (Overlap Le I J))
      (∀ I I' J J' : Stream FiniteRatio, Overlap Le I I' → Overlap Le J J' →
        Omega.And (Overlap Le (add I J) (add I' J')) (Overlap Le (mul I J) (mul I' J'))) :=
  Omega.And.intro
    (fun _ _ => Omega.Iff.intro
      (fun h k => RatioInterval.overlap_neg_iff.mp (h k))
      (fun h k => RatioInterval.overlap_neg_iff.mpr (h k)))
    (fun _ _ _ _ h g => Omega.And.intro
      (fun k => RatioInterval.overlap_add (h k) (g k))
      (fun k => RatioInterval.overlap_mul (h k) (g k)))

/-- The laws of addition and multiplication that hold for streams without a quotient. Equality of
streams means that their endpoints are equal as ratios at every level. Both operations are
commutative and associative, `0` is neutral for sums and absorbing for products, and a negative can
be taken out of a product. The unit law and the law of the negative, the latter up to overlap, hold
exactly for ordered streams. -/
theorem ring_laws :
    Omega.And
      (∀ I J : Stream FiniteRatio,
        Omega.And (Same (add I J) (add J I))
          (Omega.And (Same (mul I J) (mul J I)) (Same (mul (neg I) J) (neg (mul I J)))))
      (Omega.And
        (∀ I J K : Stream FiniteRatio,
          Omega.And (Same (add (add I J) K) (add I (add J K)))
            (Same (mul (mul I J) K) (mul I (mul J K))))
        (∀ I : Stream FiniteRatio,
          Omega.And (Same (add (const zero) I) I)
            (Omega.And (Same (mul (const zero) I) (const zero))
              (Omega.And (Omega.Iff (Same (mul (const one) I) I) (Ordered Le I))
                (Omega.Iff (Overlap Le (add I (neg I)) (const zero)) (Ordered Le I)))))) :=
  Omega.And.intro
    (fun I J => Omega.And.intro
      (fun k => RatioInterval.add_comm (level I k) (level J k))
      (Omega.And.intro
        (fun k => RatioInterval.mul_comm (level I k) (level J k))
        (fun k => RatioInterval.neg_mul (level I k) (level J k))))
    (Omega.And.intro
      (fun I J K => Omega.And.intro
        (fun k => RatioInterval.add_assoc (level I k) (level J k) (level K k))
        (fun k => RatioInterval.mul_assoc (level I k) (level J k) (level K k)))
      (fun I => Omega.And.intro
        (fun k => RatioInterval.zero_add (level I k))
        (Omega.And.intro
          (fun k => RatioInterval.zero_mul (level I k))
          (Omega.And.intro
            (Omega.Iff.intro
              (fun h k => (RatioInterval.one_mul_iff (level I k)).mp (h k))
              (fun h k => (RatioInterval.one_mul_iff (level I k)).mpr (h k)))
            (Omega.Iff.intro
              (fun h k => (RatioInterval.overlap_add_neg_iff (level I k)).mp (h k))
              (fun h k => (RatioInterval.overlap_add_neg_iff (level I k)).mpr (h k)))))))

/-- Distributivity. For all streams each interval of `I * (J + K)` lies in that of `I * J + I * K`,
so the two overlap. Their endpoints are equal as ratios for all ordered `J` and `K` exactly when
the two endpoints of every interval of `I` are equal as ratios. -/
theorem distributivity :
    Omega.And
      (∀ I J K : Stream FiniteRatio,
        Omega.And
          (∀ k, RatioInterval.Inside (level (mul I (add J K)) k)
            (level (add (mul I J) (mul I K)) k))
          (Overlap Le (mul I (add J K)) (add (mul I J) (mul I K))))
      (∀ I : Stream FiniteRatio,
        Omega.Iff
          (∀ J K : Stream FiniteRatio, Ordered Le J → Ordered Le K →
            Same (mul I (add J K)) (add (mul I J) (mul I K)))
          (∀ k, Equivalent (I.lower k) (I.upper k))) :=
  Omega.And.intro
    (fun I J K => Omega.And.intro
      (fun k => RatioInterval.mul_add_inside (level I k) (level J k) (level K k))
      (fun k => RatioInterval.overlap_mul_add (level I k) (level J k) (level K k)))
    (fun I => Omega.Iff.intro
      (fun h k => (RatioInterval.mul_add_same_iff (level I k)).mp (fun J K oJ oK =>
        h (ofLevels (fun _ => J)) (ofLevels (fun _ => K)) (fun _ => oJ) (fun _ => oK) k))
      (fun h J K oJ oK k => (RatioInterval.mul_add_same_iff (level I k)).mpr (h k)
        (level J k) (level K k) (oJ k) (oK k)))

/-- Order, nesting and kept bounds under the operations. A negative has each of these properties
exactly when the stream has it, and sums inherit them. A product is ordered whatever its factors
are, and nested if the factors are nested and ordered. The magnitudes of a nested ordered stream
do not increase. -/
theorem structure_preserved :
    Omega.And
      (∀ I : Stream FiniteRatio,
        Omega.And (Omega.Iff (Ordered Le (neg I)) (Ordered Le I))
          (Omega.And (Omega.Iff (Nested Le (neg I)) (Nested Le I))
            (Omega.And (Omega.Iff (Keeps Le (neg I)) (Keeps Le I))
              (Nested Le I → Ordered Le I →
                ∀ k m, Omega.Nat.le k m → Le (magnitude I m) (magnitude I k)))))
      (∀ I J : Stream FiniteRatio,
        Omega.And (Ordered Le I → Ordered Le J → Ordered Le (add I J))
          (Omega.And (Nested Le I → Nested Le J → Nested Le (add I J))
            (Omega.And (Keeps Le I → Keeps Le J → Keeps Le (add I J))
              (Omega.And (Ordered Le (mul I J))
                (Nested Le I → Ordered Le I → Nested Le J → Ordered Le J →
                  Nested Le (mul I J)))))) :=
  Omega.And.intro
    (fun I => Omega.And.intro
      (Omega.Iff.intro
        (fun h k => (RatioInterval.ordered_neg_iff (level I k)).mp (h k))
        (fun h k => (RatioInterval.ordered_neg_iff (level I k)).mpr (h k)))
      (Omega.And.intro
        (Omega.Iff.intro
          (fun h k m hm => (RatioInterval.inside_neg_iff (I := level I m) (J := level I k)).mp
            (h k m hm))
          (fun h k m hm => (RatioInterval.inside_neg_iff (I := level I m) (J := level I k)).mpr
            (h k m hm)))
        (Omega.And.intro (RatioInterval.Sequence.keeps_neg_iff (I := level I))
          (fun n o k m hm =>
            RatioInterval.magnitude_le_of_inside (I := level I m) (J := level I k)
              (o m) (n k m hm)))))
    (fun I J => Omega.And.intro
      (fun hI hJ k => RatioInterval.ordered_add (I := level I k) (J := level J k) (hI k) (hJ k))
      (Omega.And.intro
        (fun hI hJ k m hm => RatioInterval.inside_add (I := level I m) (I' := level I k)
          (J := level J m) (J' := level J k) (hI k m hm) (hJ k m hm))
        (Omega.And.intro (RatioInterval.Sequence.keeps_add (I := level I) (J := level J))
          (Omega.And.intro (fun k => RatioInterval.ordered_mul (level I k) (level J k))
            (fun nI oI nJ oJ k m hm => RatioInterval.mul_inside (I := level I m)
              (I' := level I k) (J := level J m) (J' := level J k)
              (oI m) (oJ m) (nI k m hm) (nJ k m hm))))))

/-- The product of ordered streams that keep their bounds keeps its bounds. -/
theorem product_keeps_bounds {I J : Stream FiniteRatio} (hI : Keeps Le I) (oI : Ordered Le I)
    (hJ : Keeps Le J) (oJ : Ordered Le J) : Keeps Le (mul I J) :=
  RatioInterval.Sequence.keeps_mul (I := level I) (J := level J) hI oI hJ oJ

/-- The order of the endpoints cannot be dropped from the statements on products. For `x < y` there
is a nested stream that keeps its bounds and whose first interval has exactly the lower endpoint `y`
and the upper endpoint `x`, while its product with `1` is not nested and does not keep its
bounds. -/
theorem order_not_removable {x y : FiniteRatio} (hxy : Lt x y) :
    Omega.Exists (fun I : Stream FiniteRatio =>
      Omega.And (Omega.Eq (I.lower Omega.Nat.zero) y)
        (Omega.And (Omega.Eq (I.upper Omega.Nat.zero) x)
          (Omega.And (Nested Le I)
            (Omega.And (Keeps Le I)
              (Omega.And (Omega.Not (Nested Le (mul (const one) I)))
                (Omega.Not (Keeps Le (mul (const one) I)))))))) :=
  (RatioInterval.Sequence.exists_nested_mul_not_keeps hxy).elim (fun I h =>
    Omega.Exists.intro (ofLevels I) h)

/-- The size of a product, for all streams, with equality as ratios. Magnitudes multiply. With
`m = magnitude` and `w = |width|`, the width of the product is the largest of `m I * w J`,
`m J * w I` and `m I * w J + m J * w I - w I * w J`. -/
theorem magnitude_width_mul (I J : Stream FiniteRatio) (k : Nat) :
    Omega.And (Equivalent (magnitude (mul I J) k) ((magnitude I k).mul (magnitude J k)))
      (Equivalent (width (mul I J) k)
        (FiniteRatio.max
          (FiniteRatio.max ((magnitude I k).mul (width J k).abs)
            ((magnitude J k).mul (width I k).abs))
          ((((magnitude I k).mul (width J k).abs).add ((magnitude J k).mul (width I k).abs)).sub
            ((width I k).abs.mul (width J k).abs)))) :=
  Omega.And.intro (RatioInterval.magnitude_mul (level I k) (level J k))
    (RatioInterval.width_mul (level I k) (level J k))

/-- The product interval consists exactly of the products of points of the two intervals. No
completeness is used, and the endpoints need not be in order. -/
theorem product_range (I J : Stream FiniteRatio) (k : Nat) (z : FiniteRatio) :
    Omega.Iff (Omega.And (Le ((mul I J).lower k) z) (Le z ((mul I J).upper k)))
      (Omega.Exists (fun x => Omega.Exists (fun y =>
        Omega.And (RatioInterval.Mem x (level I k))
          (Omega.And (RatioInterval.Mem y (level J k)) (Equivalent z (x.mul y)))))) :=
  RatioInterval.mul_range (level I k) (level J k) z

/-- Moduli of sums and products. For a product, `A` and `B` bound the magnitudes; the reciprocal
of zero is zero, which covers a factor that is constantly `[0, 0]`. -/
theorem explicit_moduli {I J : Stream FiniteRatio} {μ ν : FiniteRatio → Nat}
    (hI : Modulus μ I) (hJ : Modulus ν J) :
    Omega.And (Modulus (fun ε => Omega.Nat.max (μ ε.half) (ν ε.half)) (add I J))
      (∀ A B : FiniteRatio, (∀ k, Le (magnitude I k) A) → (∀ k, Le (magnitude J k) B) →
        Modulus
          (fun ε => Omega.Nat.max (μ (ε.mul (B.add B).inv)) (ν (ε.mul (A.add A).inv)))
          (mul I J)) :=
  Omega.And.intro (RatioInterval.Sequence.modulus_add (I := level I) (J := level J) hI hJ)
    (fun _ _ hA hB => RatioInterval.Sequence.modulus_mul (I := level I) (J := level J) hI hJ hA hB)

end D5.S3.Analysis.IntervalStreams.RationalArithmetic
