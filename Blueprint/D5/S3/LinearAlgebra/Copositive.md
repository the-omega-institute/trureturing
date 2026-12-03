# Copositive and SPN matrices

## Abstract

Copositive and SPN cones, zero supports, and positive semidefinite principal blocks.

The matrices are real with finite index types. Write q_A(z) for zᵀAz. The empty index type and singular positive semidefinite blocks are allowed.

**Definition 1.1 (Copositivity).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.COP`

*Formalization.* `D5/S3/LinearAlgebra/Copositive.COP` (`✓ std3`).

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

A matrix A is copositive when it is symmetric and q_A(x) ≥ 0 for every entrywise nonnegative real vector x. See the 2016 introduction, p. 1.

**Definition 1.2 (Positive semidefinite plus nonnegative).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.SPN`

*Formalization.* `D5/S3/LinearAlgebra/Copositive.SPN` (`✓ std3`).

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

A matrix A is SPN when A = P + N for a positive semidefinite P and a symmetric entrywise nonnegative N. The supports of both summands are unrestricted. See the 2016 introduction, p. 1.

**Theorem 1.3 (Quadratic testing on the orthant).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.quad_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.quad_nonneg` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

For copositive A and any entrywise nonnegative x, the value q_A(x) is nonnegative by the defining condition in the 2016 introduction.

**Theorem 1.4 (Positive semidefinite minorant).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.spn_of_posSemidef_le`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.spn_of_posSemidef_le` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

If A is symmetric and a positive semidefinite matrix P lies entrywise below A, then A is SPN with residual A − P. This is the minorant criterion used in the proof of Lemma 4.2.

**Theorem 1.5 (Positive semidefinite matrices are SPN).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.spn_of_posSemidef`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.spn_of_posSemidef` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

Every positive semidefinite real matrix is SPN, using the zero residual in the cone sum of §2.1.

**Theorem 1.6 (SPN implies copositivity).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.cop`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.cop` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

An SPN matrix is symmetric, and both terms of its decomposition have nonnegative quadratic value on the nonnegative orthant. See the 2016 introduction, p. 1.

Both predicates imply symmetry and are preserved by addition. Copositivity is preserved by scaling by a nonnegative real. If B satisfies either predicate and A is symmetric and entrywise at least B, then A satisfies that predicate. Copositivity restricts along an injective principal index map by zero extension of the test vector. SPN restricts along any principal index map by restricting the two summands.

**Theorem 1.7 (Closedness of the copositive cone).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.isClosed_COP`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.isClosed_COP` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

The copositive matrices are closed in the finite entry topology. Symmetry and each fixed nonnegative vector's quadratic inequality are closed conditions. Closedness is stated in the 2016 introduction, p. 2.

**Theorem 1.8 (Closedness of the SPN cone).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.isClosed_SPN`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.isClosed_SPN` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

The SPN matrices are closed in the finite entry topology. Along a convergent sequence of SPN matrices, each PSD summand has nonnegative diagonal bounded above by the corresponding SPN matrix's diagonal. Testing it on sums and differences of two coordinate vectors bounds every entry. A convergent subsequence of the PSD summands gives a PSD minorant of the limit. Closedness is stated in the 2016 introduction, p. 2.

**Theorem 1.9 (Copositive diagonal).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.diag_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.diag_nonneg` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

Every diagonal entry of a copositive matrix is nonnegative by testing the defining inequality from the 2016 introduction on a coordinate vector.

**Theorem 1.10 (Row at a zero diagonal).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.row_nonneg_of_diag_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.row_nonneg_of_diag_eq_zero` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

If the diagonal entry of a copositive matrix is zero at i, every entry of row i is nonnegative. Lemma 2.6(a) gives the off-diagonal entries, and the diagonal is zero by hypothesis.

**Definition 1.11 (Positive support).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.positiveSupport`

*Formalization.* `D5/S3/LinearAlgebra/Copositive.positiveSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive support of any real vector z is the finite set of indices i with zᵢ > 0.

**Theorem 1.12 (Membership in the positive support).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.mem_positiveSupport`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.mem_positiveSupport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An index belongs to positiveSupport z exactly when the corresponding component of z is strictly positive.

**Definition 1.13 (Zero-gradient indices).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.zeroGradient`

*Formalization.* `D5/S3/LinearAlgebra/Copositive.zeroGradient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any real matrix A and vector z, zeroGradient is the finite set of indices i with (Az)ᵢ = 0.

**Theorem 1.14 (Membership in the zero-gradient set).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.mem_zeroGradient`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.mem_zeroGradient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An index belongs to zeroGradient A z exactly when the corresponding component of Az vanishes.

**Theorem 1.15 (Gradient at a copositive zero).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.mulVec_nonneg_of_zero`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.mulVec_nonneg_of_zero` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

If A is copositive, z is entrywise nonnegative, and q_A(z) = 0, then (Az)ᵢ ≥ 0 at every index i. A positive coordinate perturbation proves Lemma 2.10(b). The Lean premise also permits z = 0.

**Theorem 1.16 (Gradient vanishes on the positive support).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.mulVec_eq_zero_of_pos`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.mulVec_eq_zero_of_pos` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

For such A and z, at every index with zᵢ > 0 one has (Az)ᵢ = 0, since every term of the zero quadratic sum is nonnegative. This is Lemma 2.10(c), with the zero vector also permitted.

**Theorem 1.17 (Positive semidefinite support blocks).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.posSemidef_submatrix_of_support`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.posSemidef_submatrix_of_support` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

Let A be copositive and z ≥ 0 with q_A(z) = 0. For any embedding e of a finite index type whose image lies in the positive support of z, the principal pullback along e is positive semidefinite. A real test vector extended by zero can be translated along z into the orthant without changing its quadratic value. Lemma 2.10(a) gives PSD on the full support. The Lean form permits a principal pullback along any such embedding.

**Theorem 1.18 (Adjoining one zero-gradient coordinate).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.posSemidef_submatrix_of_support_insert`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.posSemidef_submatrix_of_support_insert` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

Let A be copositive, z ≥ 0 with q_A(z) = 0, and (Az)ᵣ = 0 at a specified index r. The principal pullback along any finite embedding whose image lies in the positive support together with r is positive semidefinite. Sign reversal makes the extra coordinate of each test vector nonnegative before translation along z.

**Theorem 1.19 (Positive semidefinite block after deleting one index).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.spn_of_psd_delete`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.spn_of_psd_delete` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

If A is copositive and deleting an index r leaves a positive semidefinite principal block Q, then A is SPN. Regularize Q by εI. A global quadratic minimum on the orthant exists by restricting to a compact ball, and single-coordinate variations give a nonnegative residual against a PSD minorant of the regularized matrix. Closedness removes ε. The criterion is Lemma 3.1.

**Theorem 1.20 (SPN from a zero of large support).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.spn_of_large_zero_support`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.spn_of_large_zero_support` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2025). *CP graphs and SPN graphs*. DOI: [10.23952/cot.2025.3](https://doi.org/10.23952/cot.2025.3). URL: <https://cot.mathres.org/issues/COT20253.pdf>.

*Commentary.*

Let A be copositive on n indices and z ≥ 0 with q_A(z) = 0. If the positive support has cardinality at least n − 1, then A is SPN. The support block is positive semidefinite and omits at most one index. See the 2025 survey, p. 7, under Zeros and minimal zeros. The Lean theorem includes the zero vector and the empty index type, with natural-number subtraction in the cardinality bound.

**Theorem 1.21 (SPN from support and gradient cardinalities).**

Lean statement: `D5/S3/LinearAlgebra/Copositive.spn_of_large_zero_support_and_gradient`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Copositive.spn_of_large_zero_support_and_gradient` (`✓ std3`). ∎

*Citation.* Naomi Shaked-Monderer (2016). *SPN graphs: when copositive = SPN*. DOI: [10.1016/j.laa.2016.07.018](https://doi.org/10.1016/j.laa.2016.07.018). URL: <https://arxiv.org/pdf/1604.02172v3>.

*Commentary.*

Let A be copositive on n indices and z ≥ 0 with q_A(z) = 0. If the positive support has cardinality at least n − 2 and the zero-gradient set has cardinality at least n − 1, then A is SPN. If the support bound alone falls short of n − 1, adjoin one zero-gradient index outside the support. The enlarged PSD block omits at most one index. This is Lemma 3.2 with the zero vector and the empty index type also included. Both cardinality bounds use natural-number subtraction.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Copositive.COP`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.SPN`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.cop`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.diag_nonneg`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.isClosed_COP`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.isClosed_SPN`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.mem_positiveSupport`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.mem_zeroGradient`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.mulVec_eq_zero_of_pos`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.mulVec_nonneg_of_zero`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.posSemidef_submatrix_of_support`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.posSemidef_submatrix_of_support_insert`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.positiveSupport`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.quad_nonneg`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.row_nonneg_of_diag_eq_zero`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.spn_of_large_zero_support`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.spn_of_large_zero_support_and_gradient`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.spn_of_posSemidef`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.spn_of_posSemidef_le`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.spn_of_psd_delete`
- Truth anchor: `D5/S3/LinearAlgebra/Copositive.zeroGradient`
