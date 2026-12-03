# Sharp exponential observation modulus

## Abstract

The exact exponential observation modulus has a sharp coefficient for every fixed original probability law with a logarithmic reciprocal strict tail.

**Theorem 1.1 (Feasibility for every sufficiently large real log budget).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingSharpLimit.sharp_lower_family`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingSharpLimit.sharp_lower_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a Borel probability measure mu on the real line with T(R)=mu((R,infinity)) and T(R)/(log R/R) tending to K > 0. Fix beta >= 0, c > 0, positive finite L,U, and measurable b with L exp(-beta x) <= b(x) <= U exp(-beta x) for every x >= 0. Put chi=(sqrt(beta)+sqrt(beta+2c))^2. For every fixed a in (0,1), the single family pi_t=reflectedTailCoupling mu (t/(a chi)) is a probability coupling with both original marginals and J(pi_t) <= exp(-t) for all sufficiently large real t. Simultaneously D(pi_t)t/log t tends to K a chi.

Use the tail-reflection estimate with eta=1-a and cutoff R=t/(a chi). Its exponent is exactly -t. Since (U^2/2)T(R) tends to zero, the cost bound is feasible eventually for every real t beyond one threshold. Multiplying D(pi_R)/T(R) -> 1 by T(qt)t/log t -> K/q, with q=1/(a chi), gives the distance coefficient. The law, weights, a and all finite constants are fixed before the log budget varies. This is a full real-parameter statement, not a selected sequence.

**Theorem 1.2 (The complete sharp fixed-marginal limit).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingSharpLimit.sharp_modulus_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingSharpLimit.sharp_modulus_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a Borel probability measure mu with mu((-infinity,0))=0 and T(R)/(log R/R) -> K > 0. Fix measurable b, beta >= 0, c > 0 and finite positive L,U satisfying the exponential sandwich for every nonnegative real x. For every probability measure pi on real pairs with both pushed-forward marginals exactly mu, let J(pi) be the integral of b(x)b(y)(exp(-cx)-exp(-cy))^2/2 and let D(pi) be the integral of min(1,abs(x-y)). Let M(epsilon) be the real supremum of D(pi) over these same couplings with J(pi) <= epsilon. Then M(epsilon)log(1/epsilon)/log(log(1/epsilon)) tends to K(sqrt(beta)+sqrt(beta+2c))^2 as epsilon tends to zero through all strictly positive reals. At beta=0 this coefficient is exactly 2Kc.

The diagonal pushforward is an exact probability self-coupling with J=D=0. The admissible value set is therefore nonempty for every nonnegative epsilon, and every value lies in [0,1]. These facts justify the real supremum and its inequalities. Bounded measurable kernels are integrated only after the nonnegative support and integrability facts have been established.

For the upper bound, fix positive cutoff slopes r <= s with theta=(beta+2c)r+beta s < 1. In the all-coupling estimate use cutoffs rt,st and auxiliary error exp(-(1-theta)t/2). Every coupling with J <= exp(-t) then has distance at most T(rt)+T(st) plus an exponentially decaying error. Multiplying by t/log t gives limiting upper coefficient K/r+K/s. If beta > 0, the slopes proportional to 1/(sqrt(beta+2c)(sqrt(beta)+sqrt(beta+2c))) and 1/(sqrt(beta)(sqrt(beta)+sqrt(beta+2c))) approach the exact coefficient from above. If beta=0, choose the first slope just below 1/(2c) and the second arbitrarily large but finite. No division by beta or infinite cutoff is used.

The lower family is feasible for every sufficiently large real t and has normalized distance limit K a chi for each fixed a in (0,1). Its distance is a value in the same original-marginal supremum. Taking arbitrary a approaching one and combining the upper estimates proves the full real t limit. The substitution t=log(1/epsilon), with exp(-t)=epsilon for every positive epsilon, gives the complete positive-epsilon limit. No extremizer, symmetry, atomlessness, finite moment, spacing assumption or replacement law appears.

The estimates preserve every original atomic marginal. The normalized conditional tail is only an intermediate measure: its exact mass is restored in the reflected coupling. The same coupling supplies both cost and distance estimates. L and U affect finite error constants and thresholds but not the leading coefficient. No uniform convergence over changing laws or changing weights is asserted.

A nontrivial full-hypothesis law is constructed in the owning Reg source from the Stieltjes CDF F(x)=1-e log(max(e,x))/max(e,x). It is a probability law supported on nonnegative reals and has strict tail e log R/R for every R >= e. The choices b(x)=exp(-beta x), L=U=1 and c=1 give checked applications at beta=0 and beta=1. This separate inhabitance witness does not replace the measure in the universal theorem.

This generic conditional theorem contains no RH or physical-preparation premise. A native application still needs its actual normalized source probability, the strict-tail/counting transfer and equality of its declared observation with J on one common coupling. Physical availability of the mathematical lower family and common physical dynamics are separate obligations.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingSharpLimit.sharp_lower_family`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingSharpLimit.sharp_modulus_limit`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/ExponentialCouplingModulus](ExponentialCouplingModulus.md)
