# Orthogonal extraction of a Huang half component

## Abstract

Orthogonal extraction of a Huang half component

**Theorem 1.1 (The eigenword agrees with the independent lift).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9HalfComponentExtraction.second_half_agrees_on_piece`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9HalfComponentExtraction.second_half_agrees_on_piece` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write T for the Huang operator on the eight retained coordinates. The first coordinate splits an eigenvalue-three word into a first half a and an opposite half (3I − T)a. Symmetry and T² = 8I give the lift pairing 18⟨a,b⟩ − 6⟨a,Tb⟩.

If a and b have disjoint supports with no edge between them, the pairing is zero. When the lift of a is ternary and the opposite half of the whole word has magnitude at most one, the pointwise deficits in the pairing are nonnegative. Their sum is zero, so the two words agree wherever the opposite half of the lift is nonzero.

For Hong–Wu–Xia Problem 2, the six-leaf K3,3 half configuration motivates the extraction. Its independent lift has 54 vertices. Extracting it rules out the disconnected compression of a connected order-126 balanced cubic component.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9HalfComponentExtraction.second_half_agrees_on_piece`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/BalancedCriticalSpectrum](../BalancedCriticalSpectrum.md)
