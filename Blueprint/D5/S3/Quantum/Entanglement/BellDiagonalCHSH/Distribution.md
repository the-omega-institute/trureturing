# The conditional Bell-diagonal CHSH distribution

## Abstract

The conditional Bell-diagonal CHSH distribution.

**Theorem 1.1 (Area in the plane chart).**

$$c<1\implies V(S)=(1-c)^2/2$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.volume_slice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Six congruent sectors give the full projected area.

**Theorem 1.2 (Reduction to a single sector).**

$$c<1\implies F(c,R)=sectorCDF(c,R)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_eq_sectorCDF` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The spectral score is invariant under permutations. The same factor multiplies the sublevel area and the full area.

**Theorem 1.3 (The conditional cumulative distribution).**

$$0<c<1\implies F(c,R)=0(R\le A),1(U\le R),12(3(k-A)^2/2+J(m)-J(k))/(1-c)^2(A<R<U)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Below or at the lower support endpoint the sublevel area is zero. At or above the upper support endpoint it is full. Between the endpoints, k is the larger quadratic root (9A + sqrt(10R squared - 9A squared)) / 10 and m is min(B, R). J is the circular primitive from the triangle and disk construction. The Horodecki criterion identifies the spectral score with half of the optimized spin CHSH value.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_eq_sectorCDF`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_exact`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.volume_slice`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice](Slice.md)
