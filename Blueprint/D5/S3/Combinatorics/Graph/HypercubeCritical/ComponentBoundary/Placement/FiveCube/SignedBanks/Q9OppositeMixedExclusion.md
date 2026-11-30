# Two mixed banks have the same transverse parity

## Abstract

Signed exterior cancellation excludes two mixed banks of opposite transverse parity.

**Theorem 1.1 (A two-bank overlap has one transverse parity).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9OppositeMixedExclusion.no_opposite_mixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9OppositeMixedExclusion.no_opposite_mixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The parity pairing gives a fixed nonzero ratio between the two compressed fields of each colour. When one bank is odd and the other is even, undoing the compression sends one raw field to the other by the signed free involution.

The involution reverses the Gram pairing. Over the field of three elements every nonzero scalar has square one, so each colour occupies a multiple of three chosen sites across the two banks. The five-axis cross-distance bound makes a mixed bank with two nonsingleton colours have two sites of each colour. Two such banks would give four sites in each colour, forcing the existence of a singleton.

The signed free involution sends a singleton to its five coordinate neighbours. The five edge contributions at the centre agree in the field of three elements and therefore agree over the reals, because each contribution is a sign. The five neighbours force the centre outside a cubic component, where balance requires a zero signed row. Four transverse edges together can cancel at most four units. This excludes the opposite-parity pair in the five-free-axis branch of Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9OppositeMixedExclusion.no_opposite_mixed`
