# Fixed-State Four-Observable Special Cases

## Abstract

Dimension four and the attained four-observable ranges at scalar and rank-one density states.

Let I be the finite linearly ordered matrix index set and F the four indices in the frame domain. Density(I) consists of positive semidefinite trace-one matrices and Mat(I,C) consists of complex square matrices on I. G and W are the entrywise real and imaginary parts of the trace pairing Tr(ρ(A−Tr(ρA)Id)(B−Tr(ρB)Id)) of two family members A and B. G > 0 means positive definiteness.

Write n for the cardinality of I and r for the rank of the state matrix. The formula for the covariance quotient dimension is evaluated in the natural numbers.

**Theorem 1.1 (The four-dimensional quotient).**

$$\forall \rho\in \operatorname{Density}\left(I\right), r(2n-r)-1=4\Leftrightarrow r=1\land n=3$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.quotient_dimension_four_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real covariance quotient has dimension four exactly when the density matrix has rank one and its size is three. With rank r and size d, dimension four gives r(2d−r)=5 and r≤d. These imply r≤2, and rank two would make the product even.

**Theorem 1.2 (The maximally mixed range).**

$$\begin{aligned}\forall \rho\in \operatorname{Density}\left(I\right),\\\rho=\frac{1}{n}Id\implies\\\{t\in \mathbb{R}\mid \exists A:F\to \operatorname{Mat}\left(I, \mathbb{C}\right), (\forall k\in F, \operatorname{Hermitian}\left(\operatorname{A}\left(k\right)\right))\land \operatorname{G}\left(\rho, A\right)>0\land \frac{\operatorname{det}\left(\operatorname{W}\left(\rho, A\right)\right)}{\operatorname{det}\left(\operatorname{G}\left(\rho, A\right)\right)}=t\}=\begin{cases}\emptyset&n<3\\\{0\}&n\ge 3\end{cases}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.maximally_mixed_four_observable_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the density matrix I/d, the attainable ratio set is empty for d below three and is the singleton {0} for d at least three. All live pairs have zero speed, and the quotient dimension is d²−1.

**Theorem 1.3 (The pure-state range).**

$$\begin{aligned}\forall \rho\in \operatorname{Density}\left(I\right),\\\operatorname{rank}\left(\rho\right)=1\implies\\\{t\in \mathbb{R}\mid \exists A:F\to \operatorname{Mat}\left(I, \mathbb{C}\right), (\forall k\in F, \operatorname{Hermitian}\left(\operatorname{A}\left(k\right)\right))\land \operatorname{G}\left(\rho, A\right)>0\land \frac{\operatorname{det}\left(\operatorname{W}\left(\rho, A\right)\right)}{\operatorname{det}\left(\operatorname{G}\left(\rho, A\right)\right)}=t\}=\begin{cases}\emptyset&n<3\\\{1\}&n=3\\{}[0,1]&n>3\end{cases}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.pure_four_observable_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a density matrix of rank one, the attainable ratio set is empty for d below three, is {1} for d equal to three, and is [0,1] for d above three. Each live pair connects the unique positive eigenvalue to a zero eigenvalue and has speed one. The quotient dimension is 2d−2.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.maximally_mixed_four_observable_range`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.pure_four_observable_range`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.quotient_dimension_four_iff`
- Dependency: [D5/S3/QuantumBounds/Designs/FixedStateFourObservable](FixedStateFourObservable.md)
