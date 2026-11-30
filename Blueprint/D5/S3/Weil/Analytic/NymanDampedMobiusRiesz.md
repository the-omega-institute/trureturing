# A uniform Riesz cutoff for damped Möbius sums

## Abstract

A uniform Riesz cutoff for damped Möbius sums

**Theorem 1.1 (Simultaneous decay in the cutoff and subpower growth in height).**

Lean statement: `D5/S3/Weil/Analytic/NymanDampedMobiusRiesz.weighted_mobius_error`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanDampedMobiusRiesz.weighted_mobius_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2002). *A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0202141v2>.

*Commentary.*

Assume zeta is zero-free to the right of the critical line away from its pole. Fix a damping offset e in (0, 1/2), a decay exponent b in (0, e), and a height exponent a > 0. For s = 1/2 + e + it, weight each term μ(n)n^(-s) by 1 − n/X for positive integers n up to X. The error from the reciprocal zeta value is at most C X^(-b) (1 + |t|)^a, with one C > 0 for all real heights and real cutoffs X ≥ 1.

The smoothed Perron integral has a quadratic denominator. Shift its line from real part 2 to −b. The pole at zero contributes the reciprocal zeta value. The pole at −1 lies to the left of the rectangle. On the shifted line the cutoff power contributes X^(-b). The reciprocal zeta growth bound can use the smaller height exponent min(a, 1/2), so the quadratic denominator leaves an integrable height factor.

The corresponding sharp truncation estimate is due to Balazard and Saias and appears as Lemma 2.1 in Báez-Duarte's paper. The Riesz weights keep the approximations in the natural-dilation span used in section 2.2. To get convergence in the half-line norm, the Mellin multiplier of the finite synthesis still needs a square-integrable majorant.

## References

- Truth anchor: `D5/S3/Weil/Analytic/NymanDampedMobiusRiesz.weighted_mobius_error`
- Dependency: [D5/S3/Analytic/Asymptotics/BarnesResidue](../../Analytic/Asymptotics/BarnesResidue.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/WeightedStieltjes/Contour](../Mertens/Cryptids/WeightedStieltjes/Contour.md)
- Dependency: [D5/S3/Weil/Mertens/LittlewoodUpstream/ZetaReciprocalSubpolynomial](../Mertens/LittlewoodUpstream/ZetaReciprocalSubpolynomial.md)
