# Two-Term Cayley–Dickson Multipliers

## Abstract

Exact ranks for two-term basis elements in the octonions and sedenions.

Start over the rationals. At each doubling the first block of basis vectors comes from the first summand. Multiply pairs (a, b) and (c, d) as (ac minus conj(d)b, da plus b conj(c)). Conjugation fixes the real basis vector and negates the remaining basis vectors. Indices start at zero. Let L denote the matrix of left multiplication, and let L with subscripts n, i, j denote L for the sum of basis vectors i and 2 to the power n−1 plus j in dimension 2 to the power n. The condition E(i, j) means that i and j are both nonzero and i differs from j.

**Theorem 1.1 (The column convention represents left multiplication).**

$$\forall (n : \mathbb{N}), \forall (a, b : \operatorname{Fin}\left(2^{n}\right)), \forall (y : \operatorname{Fin}\left(2^{n}\right) \to \mathbb{Q}), \operatorname{mulVec}\left(\operatorname{left}\left(a, b\right), y\right) = \operatorname{multiply}\left(e_{a} + e_{b}, y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonLeftRank.left_is_multiply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the matrix to a vector and expand along the two basis terms on the left.

**Theorem 1.2 (All sixteen octonion matrices have rank eight).**

$$\forall (i, j : \operatorname{Fin}\left(2^{2}\right)), \operatorname{rank}\left(L_{3,i,j}\right) = 8$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonLeftRank.octonion_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each column has two entries of magnitude one. The product of the four signs in a paired block is negative: the two-bit exponent has zero polar term. Each block therefore contributes both columns, giving eight in all.

**Theorem 1.3 (Exact rank classification in dimension sixteen).**

$$\forall (i, j : \operatorname{Fin}\left(2^{3}\right)), \operatorname{rank}\left(L_{4,i,j}\right) = \operatorname{if}\left(\operatorname{E}\left(i, j\right)\right) \operatorname{then}\left(12\right) \operatorname{else}\left(16\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Column k can share nonzero rows only with its partner obtained by XOR with the two left indices. Keep both columns in an orthogonal pair and one in a parallel pair. The retained Gram matrix has diagonal entries two on exactly the retained indices. It supplies a lower bound on rank. Reconstruction of every original column from the retained columns supplies the upper bound. In three bits the sign product is positive precisely when the determinant of the two low index vectors and the low column vector is one over the field of two elements. The determinant is zero everywhere for dependent index vectors. If the index vectors are nonzero and distinct, the determinant is a nonzero linear functional in the column vector. Translating by any vector where it is one interchanges the two fibers, leaving four singular pairs and twelve independent columns.

**Theorem 1.4 (Nullity, counts, signed zero product and tensor rank).**

$$(\forall (i, j : \operatorname{Fin}\left(2^{3}\right)), \operatorname{nullity}\left(L_{4,i,j}\right) = \operatorname{if}\left(\operatorname{E}\left(i, j\right)\right) \operatorname{then}\left(4\right) \operatorname{else}\left(0\right) \land \operatorname{rank}\left(\operatorname{tensorCube}\left(L_{4,i,j}\right)\right) = \operatorname{if}\left(\operatorname{E}\left(i, j\right)\right) \operatorname{then}\left(1728\right) \operatorname{else}\left(4096\right) \land \operatorname{nullity}\left(\operatorname{tensorCube}\left(L_{4,i,j}\right)\right) = \operatorname{if}\left(\operatorname{E}\left(i, j\right)\right) \operatorname{then}\left(2368\right) \operatorname{else}\left(0\right)) \land \operatorname{card}\left((\{(i, j) \in \operatorname{Fin}\left(2^{3}\right) \times \operatorname{Fin}\left(2^{3}\right) \mid \operatorname{E}\left(i, j\right)\})\right) = 42 \land \operatorname{card}\left((\{(i, j) \in \operatorname{Fin}\left(2^{3}\right) \times \operatorname{Fin}\left(2^{3}\right) \mid \neg \operatorname{E}\left(i, j\right)\})\right) = 22 \land \operatorname{multiply}\left(e_{1} + e_{10}, e_{4} - e_{15}\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_statistics` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the rank from sixteen to obtain the nullity. There are seven nonzero indices, so the exceptional set has forty-nine pairs minus seven diagonal pairs. The complement has sixty-four minus forty-two pairs. Column reconstruction gives a kernel vector for every discarded column. For column fifteen of the specified matrix the retained partner is four and the coefficient is one, giving the signed vector. The tensor cube means the tensor product of L with itself, tensored on the right by L once more. The image of a tensor product of linear maps is the tensor product of the images via their split inclusions, so the cube rank is twelve cubed in the exceptional cases and sixteen cubed in the others. The cube's domain has dimension 4096, giving both nullities.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonLeftRank.left_is_multiply`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonLeftRank.octonion_rank`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_rank`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_statistics`
