# The size of a three-round fooling family

## Abstract

Three fixed half-duplex data rounds with exact checks have sharp capacity ten.

**Theorem 1.1 (Exactly the finite label sets of size at most ten).**

$$\forall I \in \operatorname{Type},\; [Fintype\left(I\right)] (\exists p \in Protocol\left(I, 3\right),\; Valid\left(p\right)) \Leftrightarrow card\left(I\right) \le 10$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/ExactCheckCapacity.capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each label determines a row of three simultaneous actions. Every listener checks a fixed expected bit. Two further directed rounds exchange the local pass bits. Both outputs must be independent of the adversary on every ordered input pair. The diagonal accepts, and each distinct pair has a rejecting order.

Group the eight letters at the first position in five ways. One group consists of all double sends. For each ordered bit pair take the double send together with the two one-way transmissions carrying the corresponding bits. Each letter belongs to two groups. Inside a group no initial mismatch is possible in either direction. Deleting that position therefore preserves compatibility and distinctness.

Counting the memberships gives at most two labels in one round and five in two rounds. Eleven three-round labels would give at least twenty-two memberships. At most five belong to the double-send group. One of the four other groups must therefore contain five labels.

Complementing bits in either direction and exchanging the players globally normalizes that group. For its two-letter tails, two groups cover at most four rows. Complementary choices of the groups force two different initial double sends. At least one of these rows ends with a listener. Move it to 04 and test the compatible triples of common neighbours with a second row. The normalized tails are 04, 25, 42, 50 and 77.

If all outside rows project to pairwise compatible tails, there are at most five. Otherwise a pair with incompatible tails needs a mismatch in the first position. Up to order the only possible first letters for such a pair are (1,5) and (2,7). Each normalized tail must admit a first letter making its row compatible with both rows of the pair. This test excludes (1,5) for incompatible tails. For (2,7) the remaining rows cannot start with 2 and have at most three possible tails. They now project injectively to compatible tails, so at most three more rows can join the pair.

For the converse, form both extensions of each normalized two-letter word by appending 4 and 5 separately. All ninety ordered pairs of distinct indices pass the compatibility tests. This forces distinctness and gives a valid protocol. Restrict the ten-label family along any injection of the given labels. This also covers the empty set.

## References

- Truth anchor: `D5/S0/Computability/ExactCheckCapacity.capacity`
- Dependency: [D5/S0/Computability/ExactCheckProtocol](ExactCheckProtocol.md)
