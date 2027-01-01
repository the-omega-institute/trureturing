# Exactly one sender on a reachability graph

## Abstract

When do private views force the same speaker?

Let the left and right vertices be the private views appearing in at least one jointly reachable pair. Join two vertices by an edge when that pair is reachable. Exactly one endpoint sends on every edge.

Complement the send bit on the right. The resulting labels agree along each edge and therefore along every walk. Conversely a Boolean choice for each connected component realizes the local send rules. Views that occur in no pair are not counted.

**Definition 1.1 (Local send actions correspond to component choices).**

Lean statement: `D5/S0/Computability/HalfDuplex/ConnectedSender.localActionsEquiv`

*Formalization.* `D5/S0/Computability/HalfDuplex/ConnectedSender.localActionsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The correspondence is a bijection on arbitrary types, with no choice of marked anchor required.

**Theorem 1.2 (Forced agreement is equivalent to reachability).**

Lean statement: `D5/S0/Computability/HalfDuplex/ConnectedSender.forced_same_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/ConnectedSender.forced_same_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A walk forces equal normalized labels. If two views are disconnected, choose different labels for their components.

**Theorem 1.3 (Finite assignment count).**

Lean statement: `D5/S0/Computability/HalfDuplex/ConnectedSender.card_localActions`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/ConnectedSender.card_localActions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For c components of the active graph there are exactly 2^c valid action pairs; each component contributes one independent bit.

**Theorem 1.4 (Three pairs force uniformity).**

Lean statement: `D5/S0/Computability/HalfDuplex/ConnectedSender.three_pairs_uniform`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/ConnectedSender.three_pairs_uniform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three reachable pairs form a path through all four views. The missing fourth pair does not break the path.

**Theorem 1.5 (Deleting the bridge permits distinct speakers).**

Lean statement: `D5/S0/Computability/HalfDuplex/ConnectedSender.diagonal_pairs_nonuniform`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/ConnectedSender.diagonal_pairs_nonuniform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The diagonal pairs split into two components, and assigning opposite speaker directions is valid.

## References

- Truth anchor: `D5/S0/Computability/HalfDuplex/ConnectedSender.card_localActions`
- Truth anchor: `D5/S0/Computability/HalfDuplex/ConnectedSender.diagonal_pairs_nonuniform`
- Truth anchor: `D5/S0/Computability/HalfDuplex/ConnectedSender.forced_same_iff`
- Truth anchor: `D5/S0/Computability/HalfDuplex/ConnectedSender.localActionsEquiv`
- Truth anchor: `D5/S0/Computability/HalfDuplex/ConnectedSender.three_pairs_uniform`
