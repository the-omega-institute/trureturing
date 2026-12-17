# Racah Grid Normalization

## Abstract

Exact weighted orthogonality and normalization of the rational Racah grid.

**Theorem 1.1 (Weighted orthogonality and squared norms).**

$$\forall k \in \mathit{Nat},\; \forall n \in \mathit{Nat},\; \forall m \in \mathit{Nat},\; n < k \Rightarrow \left(m < k \Rightarrow \sum_{i\in\mathrm{range}\left(k\right)}((((2) \cdot (\mathrm{rat}\left(i\right)) + 1) \cdot (\mathrm{racahPolynomial}\left(k, n, i\right))) \cdot (\mathrm{racahPolynomial}\left(k, m, i\right))) = \mathrm{ite}\left(n = m, \mathrm{div}\left((\mathrm{rat}\left(k\right))^{2}, (2) \cdot (\mathrm{rat}\left(n\right)) + 1\right), 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/ZeitlinSixJ/GridNormalization.racah_grid_orthogonality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The grid points are i(i+1) for i from zero through k-1, with weight 2i+1. Distinct Racah ranks have zero weighted pairing. Rank n has squared norm k squared divided by 2n+1, which gives 1 divided by 2n+1 after normalizing the weights to mass one. The same identity gives squared norm one at the single point for k=1.

The rational recurrence turns the antisymmetric pairing into a telescoping sum whose boundary fluxes vanish. The factorial expression for each Newton term gives self-duality of the value matrix. The weighted value matrix then has diagonal square, and commutation with its square identifies each diagonal entry with the one at rank zero.

The finite norm and the Racah parameters are described in Books #10412, equation (2) and the weighted norm derivation, and in DLMF 18.25.9–12 and 18.26.3.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/ZeitlinSixJ/GridNormalization.racah_grid_orthogonality`
- Dependency: [D5/S3/Quantum/Algebra/ZeitlinSixJ/Expansion](Expansion.md)
