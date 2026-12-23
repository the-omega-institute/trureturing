# Preparing the orthogonal state on the cube

## Abstract

Exact qubit instruments for reversing the eight cube rays from four or five copies.

Suppose an unknown pure qubit is promised to be one of the eight cube vertices on the Bloch sphere. In stereographic coordinates its spinor is proportional to (1,z). Write u for the squared modulus of z. The two allowed values are 2 plus or minus the square root of 3, and the four azimuths on each latitude satisfy z to the fourth power equal to u squared. The spinor (-conjugate(z),1) spans the orthogonal line. An N-fold tensor of identical spinors lies in the symmetric space of dimension N+1. Its unnormalized Dicke coordinate of weight j is z to the power j multiplied by the square root of the binomial coefficient choosing j out of N.

**Theorem 1.1 (A heralded four-copy instrument).**

$$\operatorname{Effect}\left(S\right) + \operatorname{Effect}\left(F\right) = 1 \land \operatorname{S}\left(rho\right) = \frac{2 tau}{3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeInstruments.four_copy_instrument` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every promised z and u the two success Kraus operators map its normalized four-copy density matrix rho to two thirds of tau, the normalized projector onto the orthogonal qubit. The success and failure operator effects, the sums of the individual adjoint products, add to the identity on the five-dimensional input space. The success probability is therefore exactly two thirds.

The two polynomial output pairs are one half of A=(1+z⁴,−4z) and B=(−4z³,1+z⁴). On a promised input their scalar multipliers of the orthogonal spinor are −2z and 2u. Before normalization the output coefficient is 4u+4u². Dividing by the fourth power of 1+u gives two thirds divided by 1+u, since (1+u)²=6u. The remaining three outcomes account exactly for the complementary effect. An upper bound for arbitrary successful instruments requires the independent classification of their allowed polynomial pairs.

**Theorem 1.2 (A deterministic five-copy channel).**

$$\exists Phi, \operatorname{Phi}\left(X\right) = \operatorname{KrausSum}\left(X\right) \land \operatorname{Phi}\left(rho\right) \cdot psi = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeInstruments.five_copy_channel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single completely positive trace-preserving channel from the six-dimensional symmetric five-copy input space to a qubit agrees with the specified Kraus sum on every input matrix X. For any promised z and any overall spinor scaling, the output on its density matrix rho annihilates the spinor psi=(1,z). With a normalized input, positivity and trace one therefore give the unique projector onto the orthogonal qubit. On the full five-qubit space, an instrument can first project onto the symmetric subspace and reset its orthogonal complement to a fixed qubit. Promised products always enter the symmetric branch.

Take the seven polynomial rows 2(A+zB), A+zB, A−zB, 3B, B, 3zA and zA. Divide every row by 4. Each row already points along the orthogonal ray on the promise. The unscaled integer coefficient Gram is diagonal with entries 16 times the binomial coefficients 1,5,10,10,5,1. After dividing column j by the square root of its binomial coefficient, the effect is the identity. The finite Kraus channel theorem supplies the physical channel and its matrix action.

## References

- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeInstruments.five_copy_channel`
- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeInstruments.four_copy_instrument`
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausChannel](../Foundation/FiniteKrausChannel.md)
