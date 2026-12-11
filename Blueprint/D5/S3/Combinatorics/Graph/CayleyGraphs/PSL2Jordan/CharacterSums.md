# Translation coefficient sums

## Abstract

Translation coefficient sums

**Theorem 1.1 (The six-factor character sum).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.quadraticChar_six_factor_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.quadraticChar_six_factor_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In odd characteristic with χ(−1) = −1, the sum of χ(u(u−1)v(v−1)(u+v)(u+v−2)) over u and v is 2−q. The diagonal part is −1. Away from it the substitution s = u/v and t = (u−1)/(v−1) separates the factors and removes the diagonal of a product sum.

**Theorem 1.2 (Projective determinant product).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the affine chart with one point at infinity, the kernel is the quadratic character of the cyclic product of three pair determinants. Repeated points give zero.

**Theorem 1.3 (Equality against equality).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_translation_correlation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_translation_correlation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With n = q+1 and the equality kernel scaled by n, its pairing against the two-coordinate translate of itself is n³q.

**Theorem 1.4 (Equality against the signed kernel).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_projectiveTriple_translation_correlation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_projectiveTriple_translation_correlation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pairing of the scaled equality kernel with the translated signed kernel is n²qχ(2).

**Theorem 1.5 (Signed kernel against equality).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_scaledEqualityTriple_translation_correlation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_scaledEqualityTriple_translation_correlation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Swapping the first two coordinates reverses the sign when χ(−1) = −1, giving −n²qχ(2).

**Theorem 1.6 (Signed kernel against signed kernel).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_translation_correlation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_translation_correlation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed pairing is −nq. The finite triples contribute q(2−q), each of the three single-infinity placements contributes −q, and all other terms vanish.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_scaledEqualityTriple_translation_correlation`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.projectiveTriple_translation_correlation`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.quadraticChar_six_factor_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_projectiveTriple_translation_correlation`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.scaledEqualityTriple_translation_correlation`
