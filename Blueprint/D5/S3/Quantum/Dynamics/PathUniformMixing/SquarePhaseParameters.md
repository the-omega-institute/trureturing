# Parameters for the odd-square phase law

## Abstract

The root word and probability parameters for the finite phase law at odd squares.

**Definition 1.1 (Evenly spaced root word).**

$$w(j) = \zeta^{2j}$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters.spacedRootWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let p and b be natural numbers with p ≥ 5 and p = 2b + 1. Assume ζ is a primitive p-th root with nonnegative real part. The word is indexed by 0 ≤ j < b. Its entries have p-th power one. If S is their sum, the geometric sum gives ζ(ζ + 1)S = −1. Since |ζ| = 1 and |ζ + 1| ≥ 1, the sum has norm at most one.

**Definition 1.2 (Grouped and correlated probabilities).**

$$x = \frac{1 - \frac{\lambda}{p + 1}}{p}, \alpha = \frac{\lambda p(p - 2)}{(p - 1)(p + 1 - \lambda)}$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters.squareMixingWeights` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real p ≥ 3 put λ = 1 + 1/(2p). Then λ > 1, both x and α lie strictly between zero and one, and x − (1 − x)/(p − 1) and −xα/(p − 2) both equal −λ/(p² − 1).

**Definition 1.3 (All-one word probability).**

$$t = \frac{\frac{b^{2}}{2b - 1} - u}{b^{2} - u}$$

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters.oppositeWordWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let b > 1 and u ≤ 1 be real. The probability t lies in [0, 1]. Weighting the squared sums b² and u by t and 1 − t gives b²/(2b − 1). The weighted average of (v − b)/(b(b − 1)) over these values of v is −1/(2b − 1), as is the weighted average of −v/b².

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters.oppositeWordWeight`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters.spacedRootWord`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters.squareMixingWeights`
