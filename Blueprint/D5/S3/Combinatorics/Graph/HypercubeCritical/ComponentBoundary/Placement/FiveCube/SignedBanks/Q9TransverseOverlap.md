# Orthogonality on the overlap of two bank supports

## Abstract

The transverse parity pairing constrains the shared banks of two colours.

**Theorem 1.1 (Two balanced cubic colours cannot share exactly one chosen bank).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseOverlap.no_single_mixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseOverlap.no_single_mixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Huang eigenspace over the three-element field is self-dual for the parity pairing. Choose one eigenvector of each colour with a nonzero value at a shared bank. Their pairing sums only over the intersection of the two supports.

If the intersection has just one bank, its two coefficients and its parity sign are nonzero, contradicting orthogonality. This excludes the one-mixed-bank cases of the five-free-axis branch of Problem 2, independently of the number of empty banks. https://arxiv.org/html/2610.09483v1#Thmproblem2

**Theorem 1.2 (Two shared banks force a fixed nonzero coordinate ratio).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseOverlap.proportional_of_inter_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseOverlap.proportional_of_inter_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Hold a witness of the second colour fixed at one shared bank. Pairing it with a witness of the first colour at the same bank shows that the second coefficient is also nonzero. Pairing it with an arbitrary witness of the first colour then gives the same coordinate ratio for every witness.

When the two shared banks have equal transverse parity, their common twist cancels. Each colour then occupies exactly the same free words in the two banks.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseOverlap.no_single_mixed`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseOverlap.proportional_of_inter_pair`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenSupport](Q9TransverseEigenSupport.md)
