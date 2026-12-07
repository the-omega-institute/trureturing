# Central quotients of subset-product comparison classes

## Abstract

A prime-order central subgroup controls each comparison count modulo its order.

The counts S, D and B range over all distinct m-element subsets A. They use, respectively, greater-than, less-than and equality of the cardinalities of AA and the right quotient set AA⁻¹. The definitions come from the dicyclic subset parity module, following Mandal and Neetu, arXiv:2602.09073v1. The central quotient and dicyclic recurrence statements come from requests 910 and 912. Request 914 gives the odd-size consequence.

**Theorem 1.1 (Prime-order central quotient congruences).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/CentralQuotientComparisonCounts.central_quotient_comparison_counts`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/CentralQuotientComparisonCounts.central_quotient_comparison_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sagar Mandal and Neetu (2026). *Exact and Asymptotic Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups*. DOI: [10.48550/arXiv.2602.09073](https://doi.org/10.48550/arXiv.2602.09073). URL: <https://arxiv.org/abs/2602.09073v1>.

*Commentary.*

Let G be any finite group, with a decidable equality instance, and let C be a subgroup contained in its center. If p is prime and Nat.card C equals p, then for every natural m and each T in {S,D,B}, T_G(m) is congruent modulo p to T_(G/C)(m/p) when p divides m and to zero otherwise. The quotient uses the normality instance from centrality and classical decidable equality. The result includes m = 0 and m = |G|.

Left translation by c in C sends AA to its translate by c² and preserves AA⁻¹. It therefore acts on each comparison class of m-element subsets. The fixed subsets are exactly the full preimages of subsets under the quotient map. For a full preimage of B, lifting one factor and solving for the other shows that its product and right quotient sets are the full preimages of BB and BB⁻¹. Each preimage cardinality is multiplied by p. This gives an equivalence from the fixed class to the same comparison class at size m/p in the quotient when p divides m. Otherwise the fixed class is empty. The finite p-group fixed-point congruence finishes the proof.

**Theorem 1.2 (Dicyclic comparison counts modulo two).**

Lean statement: `D5/S3/FiniteGroups/SubsetProducts/CentralQuotientComparisonCounts.dicyclic_comparison_counts`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/SubsetProducts/CentralQuotientComparisonCounts.dicyclic_comparison_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sagar Mandal and Neetu (2026). *Exact and Asymptotic Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups*. DOI: [10.48550/arXiv.2602.09073](https://doi.org/10.48550/arXiv.2602.09073). URL: <https://arxiv.org/abs/2602.09073v1>.

*Commentary.*

Let q, r and m be natural numbers with q odd, put n = 2ʳq and d = 2^(r+1). Mathlib's QuaternionGroup n has order 4n and DihedralGroup q has order 2q. For each T in {S,D,B}, the count T in QuaternionGroup n at size m is congruent modulo two to T in DihedralGroup q at size m/d when d divides m and to zero otherwise. The result includes both size endpoints and the case q = 1. The size m is unrestricted.

The first homomorphism sends the two dicyclic constructors to the rotation and reflection constructors with exponents reduced modulo n. The extra n in the product of two dicyclic reflection-type elements reduces to zero. The subsequent dihedral maps reduce exponents from modulus 2k to modulus k, preserving the two constructor types. Each map is surjective with a central kernel of order two. Applying the one-step congruence at the dicyclic map and at each of the r dihedral maps gives the divisibility condition and the quotient size in the statement.

For request 914, factor any n ≥ 1 into 2ʳq with q odd. If m is odd, then 2^(r+1) cannot divide m. Each of the three residues is therefore zero modulo two. This proves evenness for all odd m with 1 ≤ m ≤ 4n, with no extra restriction on n.

## References

- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/CentralQuotientComparisonCounts.central_quotient_comparison_counts`
- Truth anchor: `D5/S3/FiniteGroups/SubsetProducts/CentralQuotientComparisonCounts.dicyclic_comparison_counts`
- Dependency: [D5/S3/FiniteGroups/SubsetProducts/DicyclicSubsetParityRefutation](DicyclicSubsetParityRefutation.md)
