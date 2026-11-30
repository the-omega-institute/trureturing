# Subtraction of overlapping Ward sectors

## Abstract

Subtraction of overlapping Ward sectors

**Definition 1.1 (Restriction along selected seams).**

Lean statement: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.restrictLowExponents`

*Formalization.* `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.restrictLowExponents` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let f be a multivariate polynomial over a commutative ring and k a finitely supported vector of natural thresholds. The restriction on a finite set S keeps a supported monomial of exponent d with its original coefficient exactly when dᵢ < kᵢ for every i in S.

**Definition 1.2 (Alternating sum of seam restrictions).**

Lean statement: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.lowExponentSum`

*Formalization.* `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.lowExponentSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite seam index type, sum the restrictions over all nonempty subsets S with integer weight (−1) to the power |S| + 1.

**Theorem 1.3 (Exact removal of the union of low sectors).**

Lean statement: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.lowExponentSum_eq`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.lowExponentSum_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The alternating sum contains exactly the supported monomials whose exponent is below threshold in at least one coordinate, each with its original coefficient. Apply finite-set inclusion–exclusion to the sets of supported exponents below threshold on each seam and weight each exponent by its monomial.

**Theorem 1.4 (Factoring the threshold monomial).**

Lean statement: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.sub_lowExponentSum_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.sub_lowExponentSum_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the alternating sum from f. Every surviving exponent d satisfies dᵢ ≥ kᵢ at every seam. Shifting those exponents to d − k gives a quotient g such that the remainder equals the monomial of exponent k and coefficient one times g. The constant coefficient of g is the coefficient of f at k.

**Theorem 1.5 (Directional coefficient after substitution and a frame multiplier).**

Lean statement: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.coeff_substituted_remainder`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.coeff_substituted_remainder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Substitute a univariate polynomial qᵢ with zero constant term at each seam in the remainder and multiply by an arbitrary univariate polynomial u. Write N = ∑ᵢ kᵢ. All coefficients of degrees less than N vanish. The coefficient at N is the constant coefficient of u times the product of the linear coefficients of qᵢ raised to kᵢ, times the original coefficient of f at k.

Each substituted threshold factor contributes its power of X. The resulting coefficient at N reads the constant term after factoring out Xᴺ. Zero linear coefficients or a zero frame constant can make this coefficient vanish.

## References

- Truth anchor: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.coeff_substituted_remainder`
- Truth anchor: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.lowExponentSum`
- Truth anchor: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.lowExponentSum_eq`
- Truth anchor: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.restrictLowExponents`
- Truth anchor: `D5/S3/VertexAlgebra/GenusFive/WardSectorSubtraction.sub_lowExponentSum_factorization`
