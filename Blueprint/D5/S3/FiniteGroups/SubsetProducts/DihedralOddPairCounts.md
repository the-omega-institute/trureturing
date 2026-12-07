# Two-element comparison classes in odd dihedral groups

## Abstract

Exact size-two comparison counts in dihedral groups of twice odd order.

**Theorem 1.1 (Exact odd dihedral pair counts).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/DihedralOddPairCounts.dihedral_odd_pair_counts`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/DihedralOddPairCounts.dihedral_odd_pair_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sagar Mandal and Neetu (2026). *Exact and Asymptotic Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups*. DOI: [10.48550/arXiv.2602.09073](https://doi.org/10.48550/arXiv.2602.09073). URL: <https://arxiv.org/abs/2602.09073v1>.

*Commentary.*

Let q ≥ 1 be odd. For the unordered two-element subsets A of Mathlib's DihedralGroup q, compare |AA| with |AA⁻¹|, where each right quotient has the form ab⁻¹. The numbers of strict product, strict quotient and balanced subsets are q(q − 1), 0 and q², respectively. This is the statement of request 913, note Lemma 5. Mandal and Neetu's Question 6.3 supplies the parity motivation.

Distinct rotations give cardinalities (3, 3), as do distinct reflections. For a rotation of exponent i paired with a reflection, the cardinalities are (2, 2) if i = 0 and (4, 2) otherwise. These distinctions use injectivity of doubling on ZMod q. The strict product class is in bijection with the nonzero rotation exponents paired with arbitrary reflection exponents. The strict quotient class is empty, so subtracting q(q − 1) from the total of (2q choose 2) gives q² balanced pairs. At q = 1 the sole pair is balanced.

## References

- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/DihedralOddPairCounts.dihedral_odd_pair_counts`
- Dependency: [D5/S3/FiniteGroups/SubsetProducts/DicyclicSubsetParityRefutation](DicyclicSubsetParityRefutation.md)
