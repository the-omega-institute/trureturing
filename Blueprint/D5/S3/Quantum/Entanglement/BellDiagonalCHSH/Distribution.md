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

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

Set A = √2(1+2c)/3, B = (1+c)/√2 and U = √(1+c²). The radius R is real. Between the support endpoints, k = (9A + √(10R²−9A²))/10 and m = min(B,R). In the displayed formula J(u) = (u√(R²−u²) + R² arcsin(u/R))/2 on 0 ≤ u ≤ R. The cited Horodecki criterion identifies the spectral score with half of the optimized spin CHSH value.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_eq_sectorCDF`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.cdf_exact`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution.volume_slice`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice](Slice.md)
