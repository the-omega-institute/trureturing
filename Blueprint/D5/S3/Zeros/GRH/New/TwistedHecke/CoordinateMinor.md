# Capped minors of the twisted Hecke coordinate matrix

## Abstract

Capped minors of the twisted Hecke coordinate matrix

**Theorem 1.1 (A capped full minor of the single twisted Hecke operator).**

Lean statement: `D5/S3/Zeros/GRH/New/TwistedHecke/CoordinateMinor.exists_twisted_hecke_capped_minor`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/TwistedHecke/CoordinateMinor.exists_twisted_hecke_capped_minor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be the twisted Hecke matrix in the reindexed basis (H × X) × Mon, where Mon is the family of monomials indexed by the letters. The entry in row ((i,c),α) and column ((j,x),β) sums over the cosets b with src(c,b) = x. The summand is u(c,b) at (i,j) times the entry at (β,α) of ρ(g(c,b)) diag(p^depth) ρ(b.out⁻¹). Under HeckeSizes, the nonunit condition on p, and injectivity of the source and transposed coset map, the matrix [A | p^m I] has a nonzero full column minor whose determinant divides p^e for e ≤ (z + κm + y)|X||I|.

The sampler and pairing matrices give d'ᵀ(βQ)d = AB with B diagonal on the input coordinates. Two applications of capped product divisibility combine the pairing minor with the sampler determinants. After removing the input diagonal by right factorization, the residue dimension bounds give the stated exponent.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/TwistedHecke/CoordinateMinor.exists_twisted_hecke_capped_minor`
- Dependency: [D5/S3/Zeros/GRH/New/TwistedHecke/ElementaryDivisors](ElementaryDivisors.md)
