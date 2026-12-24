# Reference mass in inverse ordinate coordinates

## Abstract

The strict inverse-ordinate reference mass has a compact-uniform two-term estimate.

**Theorem 1.1 (Uniform expansion down to the zero endpoint).**

Lean statement: `D5/S3/Weil/ZetaTail/InverseOrdinateMass.referenceLaw_inverseOrdinateMass_twoTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/InverseOrdinateMass.referenceLaw_inverseOrdinateMass_twoTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard P. Brent, David J. Platt and Timothy S. Trudgian (2021). *Accurate estimation of sums over zeros of the Riemann zeta-function*. DOI: [10.1090/mcom/3652](https://doi.org/10.1090/mcom/3652). URL: <https://arxiv.org/abs/2009.13791v1>.

*Commentary.*

Fix A > 0, let M be firstLiMass, and write F_G(x) for (G/log G) times the reference mass of {u > 0 : G/u < x}. For all sufficiently large G, uniformly for x in [0,A], F_G(x) equals x/(πM) plus [x(1 − log(2π)) − x log x]/(πM log G) up to C_A log G/G.

At x > 0, the preimage is the open ray (G/x,∞). At x = 0, the event is empty and both terms vanish. After rescaling, the absolute remainder is at most a constant times (x log G − x log x)²/(G log G). Continuity of x log x on [0,A] gives a common bound and the stated error. The estimate leaves the limiting signed-profile optimization open.

## References

- Truth anchor: `D5/S3/Weil/ZetaTail/InverseOrdinateMass.referenceLaw_inverseOrdinateMass_twoTerms`
- Dependency: [D5/S3/Weil/ZetaTail/PositiveOrdinateStrictMass](PositiveOrdinateStrictMass.md)
