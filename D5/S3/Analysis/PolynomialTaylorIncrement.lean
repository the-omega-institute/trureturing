/- GID: D5/S3/Analysis/PolynomialTaylorIncrement
   generality: G
   mirror-B: D5/B/S3/Analysis/PolynomialTaylorIncrement
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The error of a Taylor polynomial of a rational polynomial at a finite step is the power of the step times an explicit quotient, and on an interval with different ends a rational interval J satisfies the error bound h^n J for all nonzero steps exactly when it contains the divided-power derivative of order n at every rational point. -/

module
prelude
public import OmegaMath.Calculus.PolynomialError.Jet
public import OmegaMath.Calculus.PolynomialError.SecondDifference
public import OmegaMath.Calculus.PolynomialError.Sharpness

/-! The increment of a polynomial with rational coefficients at a finite rational step.

A polynomial `p` is the finite list of its coefficients, starting with the constant one. The number
`derivativeAt n p x` is the divided-power derivative of order `n`, that is, the ordinary derivative
of order `n` divided by `n!`. The number `quotient n p x h` is the remaining factor of the Taylor
formula. It is a polynomial expression in `x`, `h` and the coefficients, so it is also defined for
the step zero. `Mem z J` says that the rational number `z` lies between the two endpoints of `J`, in
whichever order these are given. The pair `⟨x, x + h⟩` therefore serves for steps of both signs.

Two interval values of a polynomial on an interval `I` are used. `horner` evaluates the nested
form, and `powerSum` adds the products of the coefficients with the powers of `I`. No intermediate
point is claimed to exist.

The theorems apply proofs from `Omega.RatioPolynomial` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.PolynomialTaylorIncrement

open Omega
open Omega.RatioPolynomial
open Omega.RatioInterval (Mem point)
open Omega.FiniteRatio (Le Equivalent zero)
open Omega.CoeffList (hasse monomial)

/-- Evaluating `p` at the second-order jet `x + η` gives the jet with the coefficients `p(x)`,
`p'(x)` and `p''(x)/2`. The value `p(x + h)` differs from the prediction
`p(x) + p'(x) h + (p''(x)/2) h²` of this jet by exactly `h³` times the Taylor quotient of order
three, for every rational point and every rational step. -/
theorem jet_prediction_error (p : Omega.List FiniteRatio) (x h : FiniteRatio) :
    Omega.And
      (RingJet2.Equivalent rationalRing (jet p x)
        ⟨value p x, derivativeAt 1 p x, derivativeAt 2 p x⟩)
      (Equivalent ((value p (x.add h)).sub (predict (jet p x) h))
        ((h.mul (h.mul h)).mul (quotient 3 p x h))) :=
  Omega.And.intro (jet_equivalent p x) (value_sub_predict_jet p x h)

/-- An interval for the error of the second-order jet at a finite step. If the third divided-power
derivative lies in `J` at every rational point between `x` and `x + h`, then `p(x + h)` minus the
prediction of the jet lies in `h³ J`. If `x` and `x + h` lie in an interval `I`, the interval value
in nested form of the third divided-power derivative on `I` can serve as `J`. -/
theorem jet_prediction_enclosure (p : Omega.List FiniteRatio) (x h : FiniteRatio) :
    Omega.And
      (∀ J : RatioInterval, (∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt 3 p y) J) →
        Mem ((value p (x.add h)).sub (predict (jet p x) h)) ((point (h.mul (h.mul h))).mul J))
      (∀ I : RatioInterval, Mem x I → Mem (x.add h) I →
        Mem ((value p (x.add h)).sub (predict (jet p x) h))
          ((point (h.mul (h.mul h))).mul (horner (hasse ratios 3 p) I))) :=
  Omega.And.intro (fun _ => value_sub_predict_jet_mem p)
    (fun _ => value_sub_predict_jet_mem_horner p)

/-- The Taylor formula of every order `n`, with its error. The value `p(x + h)` is the Taylor
polynomial with the terms below degree `n` plus `h ^ n` times the Taylor quotient. If the
divided-power derivative of order `n` lies in `J` at every rational point between `x` and
`x + h`, the error lies in `h ^ n J`. For `x` and `x + h` in `I`, both interval values of this
derivative on `I` can serve as `J`. -/
theorem taylor_error_enclosure (n : Omega.Nat) (p : Omega.List FiniteRatio)
    (x h : FiniteRatio) :
    Omega.And
      (Equivalent (value p (x.add h))
        ((taylorSum n p x h).add ((ratios.pow h n).mul (quotient n p x h))))
      (Omega.And
        (∀ J : RatioInterval, (∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt n p y) J) →
          Mem (error n p x h) ((point (ratios.pow h n)).mul J))
        (∀ I : RatioInterval, Mem x I → Mem (x.add h) I →
          Omega.And
            (Mem (error n p x h) ((point (ratios.pow h n)).mul (horner (hasse ratios n p) I)))
            (Mem (error n p x h)
              ((point (ratios.pow h n)).mul (powerSum (hasse ratios n p) I))))) :=
  Omega.And.intro (value_add_eq n p x h)
    (Omega.And.intro (fun _ => error_mem n p)
      (fun _ hx hh => Omega.And.intro (error_mem_horner n p hx hh) (error_mem_powerSum n p hx hh)))

/-- The condition on the derivative cannot be weakened. Let the endpoints of `I` be different. An
interval `J` satisfies that the Taylor error of order `n` lies in `h ^ n J` for all pairs of points
`x` and `x + h` of `I` with `h ≠ 0` exactly when `J` contains the divided-power derivative of order
`n` at every rational point of `I`. -/
theorem taylor_error_enclosure_iff (n : Omega.Nat) (p : Omega.List FiniteRatio)
    {I : RatioInterval} (J : RatioInterval) (different : Omega.Not (Equivalent I.lower I.upper)) :
    Omega.Iff
      (∀ x h, Mem x I → Mem (x.add h) I → Omega.Not (Equivalent h zero) →
        Mem (error n p x h) ((point (ratios.pow h n)).mul J))
      (∀ y, Mem y I → Mem (derivativeAt n p y) J) :=
  error_mem_iff n p J different

/-- A bound computed from the coefficients. If `|x| ≤ X` and `|x + h| ≤ X`, the Taylor error of
order `n` is at most `|h ^ n|` times the divided-power derivative of order `n`, at `X`, of the
polynomial with the absolute values of the coefficients. For `c X ^ n` the error is exactly
`c h ^ n`, at every point and every step. -/
theorem taylor_error_bound (n : Omega.Nat) :
    Omega.And
      (∀ (p : Omega.List FiniteRatio) {x h X : FiniteRatio}, Le x.abs X → Le (x.add h).abs X →
        Le (error n p x h).abs ((ratios.pow h n).abs.mul (derivativeAt n (absolute p) X)))
      (∀ c x h : FiniteRatio,
        Equivalent (error n (monomial ratios n c) x h) ((ratios.pow h n).mul c)) :=
  Omega.And.intro (fun p => abs_error_le n p) (error_monomial n)

/-- The centred second difference `(p(x + h) - 2 p(x) + p(x - h)) / h²` at a step `h ≠ 0`. If the
fourth divided-power derivative lies in `J` at every rational point between `x - h` and `x + h`, it
differs from the second derivative `p''(x)` by an element of `h² (J + J)`. If `|x| + |h| ≤ X`, it
differs from `p''(x)` by at most `C h²`, where `C` is twice the fourth divided-power derivative at
`X` of the polynomial with the absolute values of the coefficients. For `c X⁴` the difference is
exactly `2 c h²`. -/
theorem second_difference_error (x : FiniteRatio) {h : FiniteRatio}
    (step : Omega.Not (Equivalent h zero)) :
    Omega.And
      (∀ (p : Omega.List FiniteRatio) (J : RatioInterval),
        (∀ y, Mem y ⟨x.sub h, x.add h⟩ → Mem (derivativeAt 4 p y) J) →
        Mem (((h.mul h).inv.mul (secondDifference p x h)).sub
            ((derivativeAt 2 p x).add (derivativeAt 2 p x)))
          ((point (h.mul h)).mul (J.add J)))
      (Omega.And
        (∀ (p : Omega.List FiniteRatio) (X : FiniteRatio), Le (x.abs.add h.abs) X →
          Le (((h.mul h).inv.mul (secondDifference p x h)).sub
              ((derivativeAt 2 p x).add (derivativeAt 2 p x))).abs
            (((derivativeAt 4 (absolute p) X).add (derivativeAt 4 (absolute p) X)).mul (h.mul h)))
        (∀ c : FiniteRatio,
          Equivalent
            (((h.mul h).inv.mul (secondDifference (monomial ratios 4 c) x h)).sub
              ((derivativeAt 2 (monomial ratios 4 c) x).add
                (derivativeAt 2 (monomial ratios 4 c) x)))
            ((c.add c).mul (h.mul h)))) :=
  Omega.And.intro (fun p _ => secondDifference_div_sub_mem p step)
    (Omega.And.intro (fun p _ => abs_secondDifference_div_sub_le_explicit p step)
      (fun c => secondDifference_div_sub_monomial c x step))

end D5.S3.Analysis.PolynomialTaylorIncrement
