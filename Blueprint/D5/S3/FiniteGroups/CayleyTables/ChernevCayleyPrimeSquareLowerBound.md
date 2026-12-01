# A lower bound for identifying Cayley-table fillings at prime-square orders

## Abstract

A lower bound on the number of cells needed to identify a group of prime-square order.

**Theorem 1.1 (Lower bound under the minor and label-pair inequalities).**

$$\forall p \in \mathbb{N},\; \forall k \in \mathbb{N},\; Prime\left(p\right) \Rightarrow \left(2^{k} < p \Rightarrow \left(binomial\left(3k, 2\right) < p^{2} \Rightarrow k + 1 \le a\left(p^{2}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound.succ_le_a_prime_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrey M. Chernev, Nikolay A. Chernev (2026). *On the Smallest Cayley Table Fill That Uniquely Determines a Group*. DOI: [10.48550/arXiv.2611.25532](https://doi.org/10.48550/arXiv.2611.25532). URL: <https://arxiv.org/abs/2611.25532v1>.

*Commentary.*

Use the shared-label convention and minimum defined in `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a`. The realization permits any label for the identity.

For a prime p and a natural number k satisfying the two strict inequalities, every realizable filling on at most k cells can be completed by both the cyclic and the elementary abelian group of order p squared. Their exponents are p squared and p, so an identifying filling must have at least k + 1 cells.

Use one variable for each label that occurs in the filling and one integral row per product equation. To count assignments that give two distinct labels the same value, append the row equating that pair. In either system, every square minor has absolute determinant at most two to the number of product rows selected. A nonzero minor of size equal to the rational rank is therefore invertible in both coefficient rings. The zero Schur complement over the rationals gives an integral adjugate identity. After reduction, the pivot gives equal solution counts in Z/(p²) and (Z/p)×(Z/p), with one free variable lost when the collision row raises the rank.

An injective solution in either ring excludes full-size collision sets. Each remaining collision set occupies a fraction 1/p² of the assignments in each ring. There are at most binomial(3k, 2) unordered pairs, so the union bound leaves an injective solution in both rings. The assignments extend to bijections on all labels. The full cyclic table gives an identifying filling, so the infimum is attained.

## References

- Truth anchor: `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25.a`
- Truth anchor: `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound.succ_le_a_prime_sq`
- Dependency: [D5/S3/FiniteGroups/CayleyTables/ChernevCayleyOrder25](ChernevCayleyOrder25.md)
