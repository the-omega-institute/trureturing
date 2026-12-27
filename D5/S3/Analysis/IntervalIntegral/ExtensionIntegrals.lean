/- GID: D5/S3/Analysis/IntervalIntegral/ExtensionIntegrals
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalIntegral/ExtensionIntegrals
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The integral of an interval extension is a nested stream of rational intervals with a computed rate, and it is monotone, linear and additive up to overlap. -/

module
prelude
public import OmegaMath.Calculus.Integral.Linear
public import OmegaMath.Calculus.Integral.Additive

/-! Integration of interval extensions as a stream of rational intervals.

A monotone interval map `F` on an interval `D` sends ordered intervals inside `D` to ordered
intervals and smaller inputs to smaller values. An interval extension also has a rate: for every
rational `e > 0` a width `precision e > 0` such that inputs of at most that width have values of
width at most `e`.

`enclosure F a b n` cuts `[a, b]` into `2 ^ n` equal pieces and adds the length of a piece times the
value of `F` there. `integral F a b` reads these enclosures at computed levels.
`Sequence.IsDyadic I` says that the intervals `I k` are ordered, nested and at most `2^-k` wide.
All endpoints are rational, and integrals are compared by overlap.

An interval extension takes a single rational value at every interval `[x, x]`. Functions with
irrational values at rational points, such as the exponential function, are not covered.

The theorems apply proofs from `Omega.Integral` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals

open Omega Omega.Integral
open Omega.FiniteRatio (Le Lt Equivalent zero dyadic)
open Omega.RatioInterval (Inside Mem Ordered Same point)
open Omega.RatioInterval.Sequence (IsDyadic Nested sample shift)

/-- Every later enclosure lies inside every earlier one. If each value of `F` is at most `M` times
as wide as its input, the enclosure of level `n` has width at most `M (b-a)² / 2^n`. -/
theorem enclosures_nested_and_narrow {D : RatioInterval} (F : IntervalMap D) {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D) :
    Omega.And (Nested (enclosure F.toFun a b))
      (∀ M : FiniteRatio,
        (∀ I, Ordered I → Inside I D → Le (F.toFun I).width (M.mul I.width)) →
          ∀ n, Le (enclosure F.toFun a b n).width.abs
            ((M.mul ((b.sub a).mul (b.sub a))).mul (dyadic n))) :=
  Omega.And.intro (nested_enclosure F hab hD)
    (fun _ hM n => abs_width_enclosure_le_factor F hab hD hM n)

/-- The integral of an interval extension is an ordered nested sequence of rational intervals of
width at most `2^-k`. The rate of `F` gives the levels: from `level F a b e` on the enclosures are
at most `e` wide, for every rational `e > 0`. -/
theorem integral_is_interval_stream {D : RatioInterval} (F : Extension D) {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D) :
    Omega.And (IsDyadic (integral F a b))
      (RatioInterval.Sequence.Modulus (level F a b) (enclosure F.map.toFun a b)) :=
  Omega.And.intro (isDyadic_integral F hab hD) (modulus_enclosure F hab hD)

/-- An interval extension belongs to one function with rational values at the rational points of
`D`. Its value at `[x, x]` is a single rational number. -/
theorem extension_has_rational_point_values {D : RatioInterval} (F : Extension D)
    {x : FiniteRatio} (h : Inside (point x) D) :
    Same (F.map.toFun (point x)) (point (F.map.toFun (point x)).lower) :=
  F.same_point h

/-- The integral is monotone. If `F` extends `f`, `G` extends `g` and `f x ≤ g x` at all rational
points of `[a, b]`, the lower end of every interval of the integral of `F` is at most the upper end
of every interval of the integral of `G`. -/
theorem integral_monotone {D : RatioInterval} (F G : Extension D)
    {f g : FiniteRatio → FiniteRatio} {a b : FiniteRatio} (hab : Le a b) (hD : Inside ⟨a, b⟩ D)
    (hf : ∀ x, Le a x → Le x b → Mem (f x) (F.map.toFun (point x)))
    (hg : ∀ x, Le a x → Le x b → Mem (g x) (G.map.toFun (point x)))
    (h : ∀ x, Le a x → Le x b → Le (f x) (g x)) (k m : Omega.Nat) :
    Le (integral F a b k).lower (integral G a b m).upper :=
  integral_mono F G hab hD hf hg h k m

/-- The integral depends only on the function, up to overlap. If the values of `F` and of `G` at
`[x, x]` contain the same number `f x` for every rational point `x` of `[a, b]`, the integrals of
`F` and `G` from `a` to `b` overlap at every level. -/
theorem integral_depends_on_point_values {D : RatioInterval} (F G : Extension D)
    {f : FiniteRatio → FiniteRatio} {a b : FiniteRatio} (hab : Le a b) (hD : Inside ⟨a, b⟩ D)
    (hF : ∀ x, Le a x → Le x b → Mem (f x) (F.map.toFun (point x)))
    (hG : ∀ x, Le a x → Le x b → Mem (f x) (G.map.toFun (point x))) :
    RatioInterval.Sequence.Overlap (integral F a b) (integral G a b) :=
  integral_unique F G hab hD hF hG

/-- The integral is linear up to overlap. The integral of `F + G` overlaps the sum of the integrals,
where both are read one level later so that the sum is again at most `2^-k` wide. The integral of
`c F` overlaps the multiple of the integral by `c`, for every rational `c`. -/
theorem integral_linear {D : RatioInterval} (F G : Extension D) {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D) :
    Omega.And
      (Omega.And
        (IsDyadic (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (integral F a b))
          (sample (shift Omega.Nat.one) (integral G a b))))
        (RatioInterval.Sequence.Overlap (integral (F.add G) a b)
          (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (integral F a b))
            (sample (shift Omega.Nat.one) (integral G a b)))))
      (∀ c : FiniteRatio, RatioInterval.Sequence.Overlap (integral (F.smul c) a b)
        (RatioInterval.Sequence.mul (RatioInterval.Sequence.const c) (integral F a b))) :=
  Omega.And.intro (integral_add F G hab hD) (fun c => integral_smul c F hab hD)

/-- The integral is additive at a rational point `c` with `a ≤ c ≤ b`. The integral from `a` to `b`
overlaps the sum of the integrals from `a` to `c` and from `c` to `b`, both read one level later,
and this sum is again ordered, nested and at most `2^-k` wide. -/
theorem integral_additive {D : RatioInterval} (F : Extension D) {a c b : FiniteRatio}
    (hac : Le a c) (hcb : Le c b) (hD : Inside ⟨a, b⟩ D) :
    Omega.And
      (IsDyadic (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (integral F a c))
        (sample (shift Omega.Nat.one) (integral F c b))))
      (RatioInterval.Sequence.Overlap (integral F a b)
        (RatioInterval.Sequence.add (sample (shift Omega.Nat.one) (integral F a c))
          (sample (shift Omega.Nat.one) (integral F c b)))) :=
  integral_cut F hac hcb hD

end D5.S3.Analysis.IntervalIntegral.ExtensionIntegrals
