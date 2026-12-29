/- GID: D5/S3/Quantum/AURICOmega/HaarMoments/StepLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/HaarMoments/StepLaw
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The factorial moments of the four coordinates on the unit three-sphere are positive and satisfy an exact step law in each coordinate, the four neighbouring moments add up to the moment, and the moment functional does not change under multiplication by the squared norm. -/

module
prelude
public import OmegaMath.Harmonic.PiFreeHaar.Functional

/-! The rational factorial moments of the four coordinates on the unit three-sphere.

For natural numbers `a, b, c, d` with sum `m`, `haarMonomial a b c d` is the rational number
`(2a)! (2b)! (2c)! (2d)! / (4^m (m+1)! a! b! c! d!)`, the moment of `w^(2a) x^(2b) y^(2c) z^(2d)`,
`sum4 a b c d` is `m`, and `haarStep a m` is `(2a + 1) / (2 (m + 2))`. A `MonomialSum` is a finite
sum of monomials in `w, x, y, z` with rational coefficients. Its `expectation` extends the moments
linearly, with the value zero for a monomial with an odd exponent.

The theorems apply proofs from `Omega.Harmonic.PiFreeHaar` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw

open Omega Omega.Harmonic.PiFreeHaar

/-- The moment of the constant one is one. Every moment `H(a, b, c, d)` with `m = a + b + c + d` is
positive, and raising one of the four arguments, say `a`, by one multiplies it by
`(2a + 1) / (2 (m + 2))`. -/
theorem haar_moment_step :
    Omega.And
      (IntRatio.Equivalent
        (haarMonomial Omega.Nat.zero Omega.Nat.zero Omega.Nat.zero Omega.Nat.zero)
        (IntRatio.ofInt Omega.Int.one))
      (∀ a b c d : Omega.Nat,
        Omega.And (IntRatio.Lt (IntRatio.ofInt Omega.Int.zero) (haarMonomial a b c d))
          (Omega.And
            (IntRatio.Equivalent (haarMonomial a.succ b c d)
              ((haarMonomial a b c d).mul (haarStep a (sum4 a b c d))))
            (Omega.And
              (IntRatio.Equivalent (haarMonomial a b.succ c d)
                ((haarMonomial a b c d).mul (haarStep b (sum4 a b c d))))
              (Omega.And
                (IntRatio.Equivalent (haarMonomial a b c.succ d)
                  ((haarMonomial a b c d).mul (haarStep c (sum4 a b c d))))
                (IntRatio.Equivalent (haarMonomial a b c d.succ)
                  ((haarMonomial a b c d).mul (haarStep d (sum4 a b c d)))))))) :=
  Omega.And.intro haarMonomial_zero (fun a b c d =>
    Omega.And.intro (haarMonomial_pos a b c d)
      (Omega.And.intro (haarMonomial_succ_first a b c d)
        (Omega.And.intro (haarMonomial_succ_second a b c d)
          (Omega.And.intro (haarMonomial_succ_third a b c d)
            (haarMonomial_succ_fourth a b c d)))))

/-- The four moments in the next degree add up to the moment itself:
`H(a+1, b, c, d) + H(a, b+1, c, d) + H(a, b, c+1, d) + H(a, b, c, d+1) = H(a, b, c, d)`. -/
theorem haar_moment_direction_sum (a b c d : Omega.Nat) :
    IntRatio.Equivalent
      ((((haarMonomial a.succ b c d).add (haarMonomial a b.succ c d)).add
        (haarMonomial a b c.succ d)).add (haarMonomial a b c d.succ))
      (haarMonomial a b c d) :=
  haarMonomial_direction_sum a b c d

/-- Multiplying a finite sum of monomials by any power of `w² + x² + y² + z²` does not change its
value under the moment functional. If `P (w² + x² + y² + z²)^m` and `Q (w² + x² + y² + z²)^n` have
the same coefficients, then `P` and `Q` have the same value. -/
theorem haar_expectation_norm_invariant :
    Omega.And
      (∀ (p : MonomialSum) (n : Omega.Nat),
        FiniteRatio.Equivalent (p.mulNormSqPow n).expectation p.expectation)
      (∀ (p q : MonomialSum) (m n : Omega.Nat),
        (∀ e, FiniteRatio.Equivalent (MonomialSum.coefficient e (p.mulNormSqPow m))
          (MonomialSum.coefficient e (q.mulNormSqPow n))) →
          FiniteRatio.Equivalent p.expectation q.expectation) :=
  Omega.And.intro MonomialSum.expectation_mulNormSqPow
    (fun _ _ m n h => MonomialSum.expectation_spherical m n h)

end D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw
