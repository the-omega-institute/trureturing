# Goldbach intervals with a common summand

## Abstract

Two successive prime windows give even sums of odd primes near any real target at least six.

**Definition 1.1 (A one-sided prime window).**

$$\forall t \in \mathbb{R},\; E\left(t\right) = \sqrt{t} (\frac{7}{4} (\operatorname{log}\left(t\right))^{2} + 2 \operatorname{log}\left(t\right))$$

*Formalization.* `D5/S3/Arith/Additive/GoldbachIntervals.radius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write E for the radius. At an upper endpoint t at least 5000, the total error from the two psi estimates, when both apply, is at most twice seven eighths of the square root times the squared logarithm. Removing higher powers at the upper endpoint costs at most twice the square root times the logarithm.

**Theorem 1.2 (A fixed first prime and a weighted supply of second primes).**

$$\forall x \in \mathbb{R},\; \forall y \in \mathbb{R},\; ((3 \le y) \land (3 \le x - y)) \Rightarrow (\exists p \in \mathbb{N},\; (\operatorname{Prime}\left(p\right)) \land (\operatorname{Odd}\left(p\right)) \land (x - y - E\left(x - y\right) < p) \land (p \le x - y) \land (E\left(x - p\right) < E\left(y + E\left(x - y\right)\right)) \land (\forall h \in \mathbb{R},\; \exists Q \in \operatorname{Finset}\left(\mathbb{N}\right),\; (\forall q \in \mathbb{N},\; (q \in Q) \Rightarrow ((\operatorname{Prime}\left(q\right)) \land (\operatorname{Odd}\left(q\right)) \land (\operatorname{Even}\left(p + q\right)) \land (x - h < p + q) \land (p + q \le x))) \land (\operatorname{min}\left(h, x - p - 2\right) < E\left(x - p\right) + \sum_{q \in Q} \operatorname{log}\left(q\right)) \land ((E\left(x - p\right) \le h) \Rightarrow (\operatorname{Nonempty}\left(Q\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/GoldbachIntervals.goldbach_intervals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Alpöge's theorem on the zeros of the Riemann zeta function gives the Riemann hypothesis used in the Schoenfeld-type estimate for psi. For a lower endpoint below 5000, the elementary upper bound for theta by the endpoint times log 4 suffices. Between 3 and 5000 the radius exceeds the endpoint itself.

Choose an odd prime in the window ending at x minus y. The remainder r equals x minus p. Count the primes above the larger of 2 and r minus h, up to and including r. Their logarithmic mass exceeds the truncated width minus E(r). When h reaches E(r), this gives a prime unless the truncation intervenes, in which case 3 is available. Distinct second primes give distinct even sums.

For y equal to 3 this places an even sum in the interval ending at x of length E(3 + E(x − 3)), open on the left. As x grows, this length has order x to the one-quarter power times the cube of log x. The result allows equal primes and does not require the sum to equal x.

## References

- Truth anchor: `D5/S3/Arith/Additive/GoldbachIntervals.goldbach_intervals`
- Truth anchor: `D5/S3/Arith/Additive/GoldbachIntervals.radius`
- Dependency: [D5/S3/Arith/Robin/OriginalEndpointFirstLayerBand](../Robin/OriginalEndpointFirstLayerBand.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/Schoenfeld](../../Weil/Mertens/Cryptids/Schoenfeld.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
