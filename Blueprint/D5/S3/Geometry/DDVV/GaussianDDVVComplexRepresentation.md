# GSE in ordinary complex Frobenius norm

## Abstract

GSE in ordinary complex Frobenius norm

**Definition 1.1 (Scalar quaternion representation).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.scalarBlock`

*Formalization.* `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.scalarBlock` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For a quaternion q=a+bi+cj+dk, scalarBlock q is the two by two complex matrix with entries a+bi, c+di in the first row and −c+di, a−bi in the second. This is the paper’s representation of z+w j.

**Definition 1.2 (Matrix complex representation).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.complexRepresentation`

*Formalization.* `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.complexRepresentation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For any finite index type A and a quaternionic matrix X on A, complexRepresentation X on Fin 2 × A assigns at ((a,i),(b,j)) the entry (a,b) of scalarBlock(X i j).

**Theorem 1.3 (Preserved multiplication).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.representation_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.representation_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For all square quaternionic matrices X and Y on the finite index, complexRepresentation (XY) equals complexRepresentation X multiplied by complexRepresentation Y.

**Theorem 1.4 (Doubled norm square).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.representation_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.representation_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For every square quaternionic matrix X, the squared ordinary complex Frobenius norm of complexRepresentation X is twice the raw quaternionic squared Frobenius norm of X. This is obtained by summing the scalar block norm identity over all matrix entries.

**Theorem 1.5 (Pointwise half factor).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.quotient_half`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.quotient_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For every finite family B of square quaternionic matrices, the DDVV quotient of the standard complex representations is half the raw quaternionic quotient, including the all-zero family. The numerator doubles and the denominator quadruples.

**Theorem 1.6 (Complex representation GSE expectation).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.gse_complex_expectation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.gse_complex_expectation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For positive n and m and sigma > 0, with d=n+4 choose(n,2), the expected DDVV quotient of the standard complex representations of sample quaternionBasis (sigma times z) under gaussianCoordinates is 2n(m−1)(d−1)/[d(md+2)]. The complex matrices have order 2n.

## References

- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.complexRepresentation`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.gse_complex_expectation`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.quotient_half`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.representation_mul`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.representation_norm`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.scalarBlock`
- Dependency: [D5/S3/Geometry/DDVV/GaussianDDVV](GaussianDDVV.md)
