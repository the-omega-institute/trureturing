# Common phase orbit for distinct odd prime paths

## Abstract

The shared path phase orbit is dense in the set cut out by equality of the two phase products.

**Definition 1.1 (Common-time even-mode orbit).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations.primeGridOrbit`

*Formalization.* `D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations.primeGridOrbit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For path denominators p and q, the orbit uses the same real time for the two even-mode frequency lists. A coordinate at index j for denominator r is the circle phase with angle 2t cos(2πj/r), where 1 ≤ j ≤ ⌊r/2⌋.

**Theorem 1.2 (Equal products characterize the closure).**

Lean statement: `D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations.closure_positive_primeGridOrbit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations.closure_positive_primeGridOrbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct odd primes p and q, the closure of the strictly positive-time orbit consists exactly of the pairs of tuples with equal coordinate products.

Over the cyclotomic field of the other conductor, the minimal polynomial of a prime-order root is the prime cyclotomic polynomial. The only polynomial relations of degree below the prime are its constant multiples. Applying this to the two symmetric coefficient lists forces every mixed integer zero relation to have one common coefficient on the left and its negative on the right. The resulting character condition is equality of the two products.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations.closure_positive_primeGridOrbit`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/DistinctPrimePhaseRelations.primeGridOrbit`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation](CartesianCyclotomicSeparation.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PositiveOrbitTransfer](PositiveOrbitTransfer.md)
