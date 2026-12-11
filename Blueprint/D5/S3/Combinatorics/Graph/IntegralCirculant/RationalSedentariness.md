# A rational criterion for integral circulant sedentariness

## Abstract

A rational criterion for integral circulant sedentariness

**Definition 1.1 (maskGraph).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.maskGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.maskGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Distinct residues modulo n are adjacent when the gcd of n with the representative of either oriented difference belongs to D.

**Definition 1.2 (leastEigenvalue).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.leastEigenvalue`

*Formalization.* `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.leastEigenvalue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For positive order, the common exponent shift uses the least eigenvalue over all positive divisors g of n.

**Definition 1.3 (necklace).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.necklace`

*Formalization.* `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.necklace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The eigenvalue at gcd class g is the sum over d in D of the integer Ramanujan sums c(n/d,g) from DivisorGrid. The rational necklace sums one monomial for each divisor g of positive n. Its coefficient is φ(n/g) and its exponent is the eigenvalue at g minus the least eigenvalue, taken in the natural numbers. At 1 the polynomial evaluates to n.

**Theorem 1.4 (amplitude norm eq necklace).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.amplitude_norm_eq_necklace`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.amplitude_norm_eq_necklace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive n, D contained in the proper divisors of n, vertex u and real time t, the return norm at u equals the complex modulus of the necklace evaluated at exp(it), divided by n. The integer eigenvalues supply the common phase from the exponent shift. Each Fourier frequency contributes weight 1/n and each gcd class has φ(n/g) frequencies.

**Theorem 1.5 (sedentary iff rational sturm).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.sedentary_iff_rational_sturm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.sedentary_iff_rational_sturm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each positive n, D contained in the proper divisors of n, and vertex u, the return norm is bounded below by a positive constant at every positive time exactly when the necklace is nonzero at -1 and the rational Sturm chain for its half-angle norm polynomial H and H derivative has equal leading-sign variations at both infinities. The sampled phase reaches the entire unit circle at positive times and the continuous necklace modulus attains its minimum there. This recovers the necklace criterion of Meagher, Monterde and Nguyen, Sedentariness in Cayley graphs, arXiv:2611.00567v1, Theorem 5.7, for the proper-divisor masks in their §9 question.

For the empty graph on six vertices, the necklace is the constant 6 and both variations are zero. For K₂, the mask is {1} at order 2. The necklace 1 + X² vanishes at i and -i, with variations 2 and 0 at negative and positive infinity. For C₆, the same mask at order 6 gives 1 + 2X + 2X³ + X⁴ and variations 3 and 1. Neither graph is sedentary.

For the unitary Cayley graph G₁₂ in Remark 5.10, the mask {1} gives the jumps 1, 5, 7 and 11 modulo 12. The necklace 1 + 2X² + 6X⁴ + 2X⁶ + X⁸ takes the value 12 at -1 and both variations are 4, so the graph is sedentary.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.amplitude_norm_eq_necklace`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.leastEigenvalue`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.maskGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.necklace`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.sedentary_iff_rational_sturm`
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid](DivisorGrid.md)
- Dependency: [D5/S3/Geometry/AlgebraicBoundary/RationalUnitCircleSturm](../../../Geometry/AlgebraicBoundary/RationalUnitCircleSturm.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra](../../../Quantum/Dynamics/CompleteGraphProducts/GraphSpectra.md)
- Dependency: [D5/S3/Quantum/Matrix/Circulant/ReturnAmplitude](../../../Quantum/Matrix/Circulant/ReturnAmplitude.md)
