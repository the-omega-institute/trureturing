/- GID: D5/S3/Analysis/IntervalStreams/PolynomialEvaluation
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/PolynomialEvaluation
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A rational polynomial and all its divided-power derivatives act on interval streams after a computed shift of levels, and the Taylor formula with its error term holds level by level for a point and a step given by streams. -/

module
prelude
public import OmegaMath.Calculus.PolynomialError.Stream

/-! Polynomials with rational coefficients on sequences of rational intervals.

A sequence `I` satisfies `IsDyadic I` when its intervals are ordered and nested and the interval at
level `k` has width at most `2 ^ -k`. Two sequences are read as the same number when their
intervals overlap at every level. `evaluate p I` is the sequence of the interval values of the
polynomial `p` in nested form. `evaluationShift p I` is a number of levels computed from the
coefficients and the first interval, and `sample (shift s) I` is the sequence `I` read from level
`s` on.

The theorems apply proofs from `Omega.RatioPolynomial` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.PolynomialEvaluation

open Omega
open Omega.RatioPolynomial
open Omega.RatioInterval (Mem Inside)
open Omega.RatioInterval.Sequence (IsDyadic Ordered Overlap sample shift)
open Omega.FiniteRatio (Equivalent zero)
open Omega.CoeffList (hasse)

/-- A polynomial with rational coefficients is a function on interval streams. If `I` and `J` are
nested at the dyadic rate and overlap at every level, the interval values of `p` along them, read
from the computed levels on, are again nested at the dyadic rate and overlap at every level. -/
theorem polynomial_respects_overlap (p : Omega.List FiniteRatio) {I J : Omega.Nat → RatioInterval}
    (hI : IsDyadic I) (hJ : IsDyadic J) (h : Overlap I J) :
    Omega.And (IsDyadic (sample (shift (evaluationShift p I)) (evaluate p I)))
      (Omega.And (IsDyadic (sample (shift (evaluationShift p J)) (evaluate p J)))
        (Overlap (sample (shift (evaluationShift p I)) (evaluate p I))
          (sample (shift (evaluationShift p J)) (evaluate p J)))) :=
  evaluate_respects_overlap p hI hJ h

/-- The divided-power derivatives of every order `n` along an interval stream. Let `q` be the
derivative of order `n` of `p`, and read the stream `I` from the level computed for `q` on. The
interval values of `q` are again nested at the dyadic rate. At every level the value contains the
derivative at each rational point `x` of the interval that is read, and the Taylor quotient of
order `n` for each pair `x`, `x + h` of its points. -/
theorem derivative_streams (n : Omega.Nat) (p : Omega.List FiniteRatio)
    {I : Omega.Nat → RatioInterval} (hI : IsDyadic I) :
    Omega.And
      (IsDyadic (evaluate (hasse ratios n p)
        (sample (shift (evaluationShift (hasse ratios n p) I)) I)))
      (∀ (k : Omega.Nat) (x : FiniteRatio),
        Mem x (sample (shift (evaluationShift (hasse ratios n p) I)) I k) →
          Omega.And
            (Mem (derivativeAt n p x) (evaluate (hasse ratios n p)
              (sample (shift (evaluationShift (hasse ratios n p) I)) I) k))
            (∀ h, Mem (x.add h) (sample (shift (evaluationShift (hasse ratios n p) I)) I k) →
              Mem (quotient n p x h) (evaluate (hasse ratios n p)
                (sample (shift (evaluationShift (hasse ratios n p) I)) I) k))) :=
  Omega.And.intro (isDyadic_derivativeAt n p hI).left
    (fun k x hx => Omega.And.intro ((isDyadic_derivativeAt n p hI).right k x hx)
      (fun _ hh => quotient_mem_derivativeAt_values n p I k hx hh))

/-- The derivative of `p` along an interval stream contains the difference quotients of `p`. At
every level the interval value of the first derivative contains `(p(x + h) - p(x)) / h` for all
rational points `x` and `x + h` with `h ≠ 0` of the interval that is read there. -/
theorem difference_quotient_in_derivative_stream (p : Omega.List FiniteRatio)
    (I : Omega.Nat → RatioInterval) (k : Omega.Nat) {x h : FiniteRatio}
    (hx : Mem x (sample (shift (evaluationShift (hasse ratios 1 p) I)) I k))
    (hh : Mem (x.add h) (sample (shift (evaluationShift (hasse ratios 1 p) I)) I k))
    (step : Omega.Not (Equivalent h zero)) :
    Mem (h.inv.mul ((value p (x.add h)).sub (value p x)))
      (evaluate (hasse ratios 1 p) (sample (shift (evaluationShift (hasse ratios 1 p) I)) I) k) :=
  RatioInterval.mem_congr (quotient_one_eq p x step)
    (quotient_mem_derivativeAt_values 1 p I k hx hh)

/-- The Taylor formula with its error term, for a point and a step that are only known through
intervals. The interval Taylor polynomial with the terms below degree `n` at the points of `I` and
the steps in `H` is increased by `H ^ n` times the interval value of the divided-power derivative of
order `n` on `L`. The result contains `p(x + h)` whenever `x` lies in `I`, `h` lies in `H`, and `x`
and `x + h` lie in `L`. For ordered sequences `I` and `H`, and `L` whose level `k` contains `I k`
and `I k + H k`, the values of `p` along `I + H` overlap this enclosure at every level. -/
theorem taylor_formula_along_streams (n : Omega.Nat) (p : Omega.List FiniteRatio) :
    Omega.And
      (∀ {I H L : RatioInterval} {x h : FiniteRatio}, Mem x I → Mem h H → Mem x L →
        Mem (x.add h) L →
        Mem (value p (x.add h)) ((intervalTaylorSum n p I H).add
          ((intervalPow H n).mul (horner (hasse ratios n p) L))))
      (∀ {I H L : Omega.Nat → RatioInterval}, Ordered I → Ordered H →
        (∀ k, Inside (I k) (L k)) → (∀ k, Inside ((I k).add (H k)) (L k)) →
        Overlap (evaluate p (RatioInterval.Sequence.add I H))
          (fun k => (intervalTaylorSum n p (I k) (H k)).add
            ((intervalPow (H k) n).mul (horner (hasse ratios n p) (L k))))) :=
  Omega.And.intro (value_mem_intervalTaylor n p) (overlap_evaluate_add n p)

end D5.S3.Analysis.IntervalStreams.PolynomialEvaluation
