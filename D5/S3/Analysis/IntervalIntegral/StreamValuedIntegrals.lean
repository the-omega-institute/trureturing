/- GID: D5/S3/Analysis/IntervalIntegral/StreamValuedIntegrals
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalIntegral/StreamValuedIntegrals
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Functions whose values at rational points are streams of rational intervals have integrals that are streams, are linear and additive, and determine the values. -/

module
prelude
public import OmegaMath.Calculus.Integral.Stream.Linear
public import OmegaMath.Calculus.Integral.Stream.Rational

/-! Integration of functions with irrational values at rational points.

A stream extension `F` on an interval `D` with rational endpoints is a sequence of monotone interval
maps `F.map 0, F.map 1, ...` on `D`, each with values inside those of the preceding one, and a rate.
For every rational `e > 0` the rate gives a width `F.precision e > 0` and a stage `F.stage e` such
that from that stage on an interval inside `D` of at most that width has a value at most `e` wide.

`F.value p` is the sequence of values at the rational point `p`, and `F.along x` applies the map
number `n` to the interval number `n` of `x`. `F.eval x` reads `F.along x` at computed levels.
`F.enclosure a b n` cuts `[a, b]` into `2 ^ n` equal pieces and adds the length of a piece times the
value of the map number `n` there. `F.integral a b` reads these enclosures at computed levels.

`IsDyadic I` says that the intervals `I k` are ordered, nested and at most `2^-k` wide. Sequences
are compared by overlap at every level, which for such sequences means equality of the numbers. An
interval extension `G : Extension D` is the case in which all maps are the same; it has one rational
value at every rational point.

The theorems apply proofs from `Omega.Integral.StreamExtension` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals

open Omega Omega.Integral
open Omega.FiniteRatio (Le Lt)
open Omega.RatioInterval (Inside point)
open Omega.RatioInterval.Sequence (IsDyadic Nested Modulus const sample shift)

/-- Values at streams. The value of `F` at an ordered nested sequence inside `D` with widths at most
`2^-k` is again such a sequence. If the values of `F` and `G` overlap at every rational point of
`D`, their values at overlapping ordered sequences inside `D` overlap. So a stream extension is a
function of the number given by its argument and is determined by its values at rational points. -/
theorem values_at_streams {D : RatioInterval} (F : StreamExtension D) :
    Omega.And
      (∀ {x : Omega.Nat → RatioInterval}, IsDyadic x → (∀ n, Inside (x n) D) →
        IsDyadic (F.eval x))
      (∀ (G : StreamExtension D) {x y : Omega.Nat → RatioInterval},
        (∀ p, Inside (point p) D → RatioInterval.Sequence.Overlap (F.value p) (G.value p)) →
        RatioInterval.Sequence.Ordered x → RatioInterval.Sequence.Ordered y →
        (∀ n, Inside (x n) D) → (∀ n, Inside (y n) D) → RatioInterval.Sequence.Overlap x y →
          RatioInterval.Sequence.Overlap (F.along x) (G.along y)) :=
  Omega.And.intro (fun c h => F.isDyadic_eval c h)
    (fun G _ _ h ox oy hx hy e => StreamExtension.overlap_along F G h ox oy hx hy e)

/-- The integral from `a` to `b` is an ordered nested sequence of rational intervals of width at
most `2^-k`. The enclosures from which it is read are nested, and the rate of `F` gives their
levels: from `F.level a b e` on they are at most `e` wide, for every rational `e > 0`. -/
theorem integral_is_interval_stream {D : RatioInterval} (F : StreamExtension D) {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D) :
    Omega.And (IsDyadic (F.integral a b))
      (Omega.And (Nested (F.enclosure a b)) (Modulus (F.level a b) (F.enclosure a b))) :=
  Omega.And.intro (F.isDyadic_integral hab hD)
    (Omega.And.intro (F.nested_enclosure hab hD) (F.modulus_enclosure hab hD))

/-- The integral is linear up to overlap. The integral of `F + G` overlaps the sum of the integrals,
where both are read one level later so that the sum is again at most `2^-k` wide. The integral of
`c F` overlaps the multiple of the integral by `c`, for every rational `c`. -/
theorem integral_linear {D : RatioInterval} (F G : StreamExtension D) {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D) :
    Omega.And
      (Omega.And
        (IsDyadic (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integral a b))
          (sample (shift Omega.Nat.one) (G.integral a b))))
        (RatioInterval.Sequence.Overlap ((F.add G).integral a b)
          (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integral a b))
            (sample (shift Omega.Nat.one) (G.integral a b)))))
      (∀ c : FiniteRatio, RatioInterval.Sequence.Overlap ((F.smul c).integral a b)
        (RatioInterval.Sequence.mul (const c) (F.integral a b))) :=
  Omega.And.intro (StreamExtension.integral_add F G hab hD) (fun c => F.integral_smul c hab hD)

/-- The integral is additive at a rational point `c` with `a ≤ c ≤ b`. The integral from `a` to `b`
overlaps the sum of the integrals from `a` to `c` and from `c` to `b`, both read one level later,
and this sum is again ordered, nested and at most `2^-k` wide. -/
theorem integral_additive {D : RatioInterval} (F : StreamExtension D) {a c b : FiniteRatio}
    (hac : Le a c) (hcb : Le c b) (hD : Inside ⟨a, b⟩ D) :
    Omega.And
      (IsDyadic (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integral a c))
        (sample (shift Omega.Nat.one) (F.integral c b))))
      (RatioInterval.Sequence.Overlap (F.integral a b)
        (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (F.integral a c))
          (sample (shift Omega.Nat.one) (F.integral c b)))) :=
  F.integral_cut hac hcb hD

/-- Integrals over all subintervals compare the values. Let `a < b`. The values of `F` are at most
those of `G` at all rational points of `[a, b]` exactly when the integral of `F` over every rational
subinterval is at most that of `G`. Here one sequence is at most another when at every level its
lower end is at most the upper end of the other. The values overlap at all rational points of
`[a, b]` exactly when the integrals over all rational subintervals overlap. -/
theorem values_compared_by_integrals {D E : RatioInterval} (F : StreamExtension D)
    (G : StreamExtension E) {a b : FiniteRatio} (hab : Lt a b) (hD : Inside ⟨a, b⟩ D)
    (hE : Inside ⟨a, b⟩ E) :
    Omega.And
      (Omega.Iff
        (∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Le (F.value x n).lower (G.value x n).upper)
        (∀ u v, Le u v → Inside ⟨u, v⟩ ⟨a, b⟩ → ∀ n,
          Le (F.enclosure u v n).lower (G.enclosure u v n).upper))
      (Omega.Iff
        (∀ x, Inside (point x) ⟨a, b⟩ → RatioInterval.Sequence.Overlap (F.value x) (G.value x))
        (∀ u v, Le u v → Inside ⟨u, v⟩ ⟨a, b⟩ →
          RatioInterval.Sequence.Overlap (F.enclosure u v) (G.enclosure u v))) :=
  Omega.And.intro (StreamExtension.value_le_iff_enclosure_le F G hab hD hE)
    (StreamExtension.overlap_value_iff F G hab hD hE)

/-- The case of rational values at rational points. The integral of an interval extension, read as a
stream extension, overlaps its integral as an interval extension. A stream extension has the values
of some interval extension at the rational points of `D` exactly when one function with rational
values gives the value of `F` at every rational point of `D`. -/
theorem rational_valued_case {D : RatioInterval} :
    Omega.And
      (∀ (G : Extension D) {a b : FiniteRatio}, Le a b → Inside ⟨a, b⟩ D →
        RatioInterval.Sequence.Overlap ((StreamExtension.ofExtension G).integral a b)
          (integral G a b))
      (∀ F : StreamExtension D,
        Omega.Iff
          (Omega.Exists (fun G : Extension D => ∀ x, Inside (point x) D →
            RatioInterval.Sequence.Overlap (F.value x) ((StreamExtension.ofExtension G).value x)))
          (Omega.Exists (fun f : FiniteRatio → FiniteRatio => ∀ x, Inside (point x) D →
            ∀ n, Inside (point (f x)) (F.value x n)))) :=
  Omega.And.intro (fun G _ _ hab hD => StreamExtension.overlap_integral_ofExtension G hab hD)
    (fun F => F.exists_extension_iff)

end D5.S3.Analysis.IntervalIntegral.StreamValuedIntegrals
