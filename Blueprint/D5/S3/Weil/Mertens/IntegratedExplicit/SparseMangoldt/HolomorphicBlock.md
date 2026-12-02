# Holomorphic Dyadic Mangoldt Blocks

## Abstract

The centered dyadic Mangoldt series is holomorphic in the right half-plane and uniformly bounded on the block disk.

**Theorem 1.1 (Real agreement, holomorphy and the disk bound).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/HolomorphicBlock.centeredBlock_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/HolomorphicBlock.centeredBlock_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural j, put N = 2ʲ and let Fⱼ(z) be the sum of Λ(n) exp(−n/(Nz)) over n ≥ 0, minus Nz. The n = 0 term vanishes. At each positive real t, Fⱼ(t) equals the centered real sum at Nt. The function is holomorphic on Re z > 0. On the closed disk of radius one about 3/2, its norm is at most 653N(j+1).

For a > 0 and Re(1/z) ≥ 2a, write u = n/N. The inequality Λ(n) ≤ log N + u follows from Λ(n) ≤ log n and log u ≤ u−1 for n ≥ 1. Splitting exp(−2au) into two factors and using u exp(−au) ≤ 1/a gives a geometric majorant with prefactor log N + 1/a and ratio exp(−a/N). A positive a can be chosen uniformly near each point of the right half-plane, giving local uniform convergence.

On the block disk, Re z ≥ 1/2 and |z| ≤ 5/2 give Re(1/z) ≥ 2/25. With a = 1/25 the geometric sum is at most (log N+25)(1+25N). Adding the norm of Nz and applying log N ≤ j and N ≥ 1 gives the stated bound. https://github.com/the-omega-institute/trureturing-requests/issues/961

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/HolomorphicBlock.centeredBlock_spec`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldtSamples](../SparseMangoldtSamples.md)
