/- GID: D5/S3/Analysis/IntervalIntegral/ComputedIntegrals
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalIntegral/ComputedIntegrals
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Integrals of rational polynomials, of Lipschitz functions and of the reciprocal are computed streams of rational intervals of stated width. -/

module
prelude
public import OmegaMath.Calculus.Integral.Polynomial
public import OmegaMath.Calculus.Integral.Lipschitz
public import OmegaMath.Calculus.Integral.Reciprocal

/-! Integrals of polynomials, of Lipschitz functions and of the reciprocal as streams of rational
intervals.

A polynomial is the list `a₀, a₁, a₂, …` of its rational coefficients. `antiderivative p` is the
list `0, a₀, a₁/2, a₂/3, …`, and `horner p I` the interval value of `p` by the rule of Horner.
`enclosure F a b n` cuts `[a, b]` into `2 ^ n` equal pieces and adds the length of a piece times
the value of `F` there. `IsDyadic I` says that the intervals `I k` are ordered, nested and at most
`2^-k` wide.

The theorems apply proofs from `Omega.Integral` and `Omega.RatioPolynomial` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalIntegral.ComputedIntegrals

open Omega Omega.Integral
open Omega.FiniteRatio (Le Lt Equivalent zero dyadic natDiv)
open Omega.RatioInterval (Inside Mem Ordered point)
open Omega.RatioInterval.Sequence (IsDyadic Nested)
open Omega.RatioPolynomial (value horner slopeBound antiderivative derivativeAt)

/-- The enclosures of the integral of a rational polynomial `p` from `a` to `b` with `a ≤ b` are
nested, the one of level `n` has width at most `M (b-a)² / 2^n` with a slope bound `M` computed from
the coefficients, and each contains `Q(b) - Q(a)` for the antiderivative `Q` taken term by term. -/
theorem polynomial_enclosures (p : Omega.List FiniteRatio) {a b : FiniteRatio} (hab : Le a b) :
    Omega.And (Nested (enclosure (horner p) a b))
      (∀ n,
        Omega.And (Le (enclosure (horner p) a b n).width.abs
            (((slopeBound p ⟨a, b⟩).mul ((b.sub a).mul (b.sub a))).mul (dyadic n)))
          (Mem ((value (antiderivative p) b).sub (value (antiderivative p) a))
            (enclosure (horner p) a b n))) :=
  Omega.And.intro (nested_enclosure_horner p hab)
    (fun n => Omega.And.intro (abs_width_enclosure_horner_le p hab n)
      (antiderivative_mem_enclosure_horner p a b n))

/-- The integral of a rational polynomial. Read a computed number of levels later, the enclosures
form an ordered nested sequence of width at most `2^-k`. A rational number lies in all of them
exactly when it is `Q(b) - Q(a)`, and `Q` has the derivative `p` at every rational point. -/
theorem polynomial_integral (p : Omega.List FiniteRatio) {a b : FiniteRatio} (hab : Le a b) :
    Omega.And (IsDyadic (polynomialIntegral p a b))
      (Omega.And
        (∀ x, Omega.Iff (∀ k, Mem x (polynomialIntegral p a b k))
          (Equivalent x ((value (antiderivative p) b).sub (value (antiderivative p) a))))
        (∀ x, Equivalent (derivativeAt Omega.Nat.one (antiderivative p) x) (value p x))) :=
  Omega.And.intro (isDyadic_polynomialIntegral p hab)
    (Omega.And.intro (mem_polynomialIntegral_iff p hab)
      (RatioPolynomial.derivativeAt_antiderivative p))

/-- The value of the integral does not depend on the interval extension. If an interval extension
`F` has values at `[x, x]` that contain `p x` at all rational points of `[a, b]`, a rational number
lies in all intervals of the integral of `F` exactly when it is `Q(b) - Q(a)`. -/
theorem extension_of_polynomial_integral (p : Omega.List FiniteRatio) {D : RatioInterval}
    (F : Extension D) {a b : FiniteRatio} (hab : Le a b) (hD : Inside ⟨a, b⟩ D)
    (h : ∀ x, Le a x → Le x b → Mem (value p x) (F.map.toFun (point x))) (x : FiniteRatio) :
    Omega.Iff (∀ k, Mem x (integral F a b k))
      (Equivalent x ((value (antiderivative p) b).sub (value (antiderivative p) a))) :=
  mem_integral_iff p F hab hD h x

/-- Functions with a Lipschitz constant. Let `f` have rational values at the rational points of
`[a, b]` with `|f x - f y| ≤ L |x - y|` there, and let `L ≥ 0`. The interval from `(f u + f v - L
(v-u)) / 2` to `(f u + f v + L (v-u)) / 2` contains the values of `f` on `[u, v]`. The integral
built from these intervals is ordered, nested and at most `2^-k` wide, and its enclosure of level
`n` has width exactly `L (b-a)² / 2^n`. -/
theorem lipschitz_function_integral (f : FiniteRatio → FiniteRatio) {a b L : FiniteRatio}
    (hab : Le a b) (hL : Le zero L) (h : Lipschitz f L ⟨a, b⟩) :
    Omega.And
      (∀ I, Inside I ⟨a, b⟩ → ∀ x, Inside (point x) I → Mem (f x) (lipschitzValue f L I))
      (Omega.And (IsDyadic (integral (lipschitzExtension ⟨a, b⟩ f L hL h) a b))
        (∀ n, Equivalent (enclosure (lipschitzValue f L) a b n).width.abs
          ((L.mul ((b.sub a).mul (b.sub a))).mul (dyadic n)))) :=
  Omega.And.intro (fun _ i _ hx => mem_lipschitzValue h i hx) (lipschitz_integral f hab hL h)

/-- The Lipschitz condition is also necessary for a linear bound of the widths. If the values of a
monotone interval map on `D` are at most `M` times as wide as the inputs, the function that it gives
at the rational points of `D` satisfies the condition with the constant `M`. -/
theorem lipschitz_condition_of_linear_width {D : RatioInterval} (F : IntervalMap D)
    {M : FiniteRatio} (hM : ∀ I, Ordered I → Inside I D → Le (F.toFun I).width (M.mul I.width)) :
    Lipschitz (fun x => (F.toFun (point x)).lower) M D :=
  lipschitz_of_factor F hM

/-- The integral of `1/x` from `a` to `b` for rational `0 < a ≤ b` is a computed stream, although
the integrand is not a polynomial. The enclosures are nested, the one of level `n` has width
exactly `(b-a)² / (a b 2^n)`, and the integral is ordered, nested and at most `2^-k` wide. -/
theorem reciprocal_integral {a b : FiniteRatio} (ha : Lt zero a) (hab : Le a b) :
    Omega.And (Nested (enclosure RatioInterval.inv a b))
      (Omega.And
        (∀ n, Equivalent (enclosure RatioInterval.inv a b n).width.abs
          (((a.mul b).inv.mul ((b.sub a).mul (b.sub a))).mul (dyadic n)))
        (IsDyadic (integral (reciprocalExtension ⟨a, b⟩ ha) a b))) :=
  Omega.And.intro (reciprocal_enclosure ha hab).left
    (Omega.And.intro (reciprocal_enclosure ha hab).right (isDyadic_reciprocal ha hab))

end D5.S3.Analysis.IntervalIntegral.ComputedIntegrals
