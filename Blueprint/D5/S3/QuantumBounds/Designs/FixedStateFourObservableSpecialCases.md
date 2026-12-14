# Fixed-State Four-Observable Special Cases

## Abstract

Dimension four and the attained four-observable ranges at scalar and rank-one density states.

**Theorem 1.1 (The four-dimensional quotient).**

$$\operatorname{D}\left(\rho\right)=4 \Leftrightarrow \left(\operatorname{rank}\left(\rho\right)=1 \land d=3\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.quotient_dimension_four_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real covariance quotient has dimension four exactly when the density matrix has rank one and its size is three. With rank r and size d, dimension four gives r(2d−r)=5 and r≤d. These imply r≤2, and rank two would make the product even.

**Theorem 1.2 (The maximally mixed range).**

$$\operatorname{ratios}\left(\rho\right)=\operatorname{scalarStateRange}\left(d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.maximally_mixed_four_observable_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the density matrix I/d, the attainable ratio set is empty for d below three and is the singleton {0} for d at least three. All live pairs have zero speed, and the quotient dimension is d²−1.

**Theorem 1.3 (The pure-state range).**

$$\operatorname{ratios}\left(\rho\right)=\operatorname{pureStateRange}\left(d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.pure_four_observable_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a density matrix of rank one, the attainable ratio set is empty for d below three, is {1} for d equal to three, and is [0,1] for d above three. Each live pair connects the unique positive eigenvalue to a zero eigenvalue and has speed one. The quotient dimension is 2d−2.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.maximally_mixed_four_observable_range`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.pure_four_observable_range`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.quotient_dimension_four_iff`
- Dependency: [D5/S3/QuantumBounds/Designs/FixedStateFourObservable](FixedStateFourObservable.md)
