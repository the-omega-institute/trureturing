/- GID: D5/S3/Arith/ContinuedFractions/RationalExpansion
   generality: G
   mirror-B: D5/B/S3/Arith/ContinuedFractions/RationalExpansion
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The convergent list of a finite ratio: its recursion, exact members and length bounds. -/

module
prelude
public import OmegaMath.Arithmetic.ContinuedFraction.Expansion

/-! The continued fraction expansion of a finite signed ratio.

`coefficients x` starts with the floor of `x` and goes on with the quotients of the Euclidean
algorithm; `convergents x` is the list of convergents computed from the back by `a + 1/z`. For a
coefficient list `p`, the first column of `continuants p` holds the last numerator and denominator
of the Euler-Wallis recurrence. The theorems apply proofs from
`Omega.Arithmetic.ContinuedFraction` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.ContinuedFractions.RationalExpansion

open Omega Omega.Arithmetic Omega.Arithmetic.ContinuedFraction
open Omega.FiniteRatio (Le Lt Equivalent zero one)

/-- The recursion of the list of convergents. Every ratio `x` is the sum of an integer
`floor x` and a fractional part in `[0, 1)`. If the fractional part is zero, the list is
`floor x` alone. Otherwise it is `floor x`, followed by `floor x + 1/z` for the convergents `z` of
the reciprocal of the fractional part. -/
theorem convergent_recursion (x : FiniteRatio) :
    Omega.And
      (Omega.And (Equivalent ((FiniteRatio.ofInt (floor x)).add (fract x)) x)
        (Omega.And (Le zero (fract x)) (Lt (fract x) one)))
      (Omega.And
        (Equivalent (fract x) zero →
          Omega.Eq (convergents x) (Omega.List.cons (FiniteRatio.ofInt (floor x)) Omega.List.nil))
        (Omega.Not (Equivalent (fract x) zero) →
          Omega.Eq (convergents x) (Omega.List.cons (FiniteRatio.ofInt (floor x))
            (Omega.List.map (fun z => (FiniteRatio.ofInt (floor x)).add z.inv)
              (convergents (fract x).inv))))) :=
  Omega.And.intro (Omega.And.intro (floor_add_fract x) (fract_bounds x)) (convergents_recursion x)

/-- The coefficient list belongs to the value of the ratio: two ratios have the same coefficients
exactly when they are equal as ratios. The convergent of the whole list is the ratio itself. -/
theorem coefficients_determine_ratio :
    Omega.And
      (∀ x y : FiniteRatio,
        Omega.Iff (Omega.Eq (coefficients x) (coefficients y)) (Equivalent x y))
      (∀ x : FiniteRatio, Equivalent (convergent (coefficients x)) x) :=
  Omega.And.intro coefficients_eq_iff convergent_coefficients

/-- The entries of the list are exactly the Euler-Wallis convergents. A ratio `z` is in the list of
`x` exactly when its numerator and denominator are the last continuants of a nonempty prefix of the
coefficients of `x`. -/
theorem mem_convergents_iff (x z : FiniteRatio) :
    Omega.Iff (Omega.List.Mem z (convergents x))
      (Omega.Exists (fun p => Omega.And
        (Omega.And (Omega.Not (Omega.Eq p Omega.List.nil))
          (Omega.Exists (fun s => Omega.Eq (Omega.List.append p s) (coefficients x))))
        (Omega.And (Omega.Eq z.num (continuants p).a)
          (Omega.Eq (IntRatio.denominator z.denPred) (continuants p).c)))) :=
  ContinuedFraction.mem_convergents_iff x z

/-- Let `d` be the denominator of `x` in lowest terms. The list has at most `2 log₂ d + 1` entries,
where `log₂` is rounded down, and if it has `L` entries, then `d` is at least the Fibonacci number
`F(L+1)`, where `F(0) = 0` and `F(1) = 1`. -/
theorem convergent_length_bounds (x : FiniteRatio) :
    let d := reducedDenominator x.num.natAbs x.denPred.succ
    let F := linearRecurrence Omega.Nat.one Omega.Nat.zero Omega.Nat.one
    Omega.And
      (Omega.Nat.le (convergents x).length
        ((Omega.Nat.one.succ.mul (Omega.Nat.log2 d)).add Omega.Nat.one))
      (Omega.Nat.le (F (convergents x).length.succ) d) :=
  Omega.And.intro (length_convergents_le_log x) (fibonacci_length_convergents_le x)

end D5.S3.Arith.ContinuedFractions.RationalExpansion
