# Translation coefficient sums

## Abstract

Translation coefficient sums

**Theorem 1.1 (The six-factor character sum).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.quadraticChar_six_factor_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.quadraticChar_six_factor_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of odd characteristic with χ(−1) = −1 and q = |F|, the sum of χ(u(u−1)v(v−1)(u+v)(u+v−2)) over u and v in F is 2−q. The full quadratic-character correlation gives the diagonal contribution −1 by taking the two shifts to be 0 and 1. Away from the diagonal, after excluding the zero terms with v = 0 or 1, the substitution s = u/v and t = (u−1)/(v−1) separates the factors.

**Definition 1.2 (Projective determinant product).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite field F, represent affine points by (a,1) and infinity by (1,0). The integer-valued kernel is the quadratic character of the cyclic product of the three pair determinants. Repeated points give zero.

**Theorem 1.3 (Equality against equality).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_translation_correlation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_translation_correlation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of odd characteristic, write q = |F| and n = q+1. Pair the integer-valued scaled equality kernel nU with itself shifted by +1 in the first coordinate and −1 in the second, fixing infinity. The pairing is n³q.

**Theorem 1.4 (Equality against the signed kernel).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_projectiveTriple_translation_correlation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_projectiveTriple_translation_correlation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of odd characteristic, write q = |F| and n = q+1. Pair the integer-valued scaled equality kernel nU with the signed kernel shifted by +1 in the first coordinate and −1 in the second, fixing infinity. The pairing over projective triples is n²qχ(2).

**Theorem 1.5 (Signed kernel against equality).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_scaledEqualityTriple_translation_correlation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_scaledEqualityTriple_translation_correlation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of odd characteristic with χ(−1) = −1, write q = |F| and n = q+1. Pair the signed kernel with the integer-valued scaled equality kernel nU shifted by +1 in the first coordinate and −1 in the second, fixing infinity. The pairing over projective triples is −n²qχ(2).

**Theorem 1.6 (Signed kernel against signed kernel).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_translation_correlation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_translation_correlation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of odd characteristic with χ(−1) = −1, write q = |F| and n = q+1. Pair the signed kernel with itself shifted by +1 in the first coordinate and −1 in the second, fixing infinity. The pairing over projective triples is −nq. The finite triples contribute q(2−q) and each of the three single-infinity placements contributes −q.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_scaledEqualityTriple_translation_correlation`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_translation_correlation`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.quadraticChar_six_factor_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_projectiveTriple_translation_correlation`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_translation_correlation`
- Dependency: [D5/S3/Arith/CharacterSums/QuadraticCharacterGram](../../../../Arith/CharacterSums/QuadraticCharacterGram.md)
