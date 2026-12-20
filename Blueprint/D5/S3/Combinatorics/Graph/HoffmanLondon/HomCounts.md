# Homomorphisms into sums and blowups

## Abstract

Connectedness determines the target summand along walks.

**Theorem 1.1 (Disjoint target sums).**

$$(U: Type*) (V: Type*) (W: Type*) [\operatorname{Finite}\left(U\right)] [\operatorname{Finite}\left(V\right)] [\operatorname{Finite}\left(W\right)] (G: \operatorname{SimpleGraph}\left(U\right)) (H: \operatorname{SimpleGraph}\left(V\right)) (K: \operatorname{SimpleGraph}\left(W\right)) \operatorname{Connected}\left(G\right) \Rightarrow \operatorname{homCount}\left(G, \operatorname{graphSum}\left(H, K\right)\right) = \operatorname{homCount}\left(G, H\right) + \operatorname{homCount}\left(G, K\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The summand containing the image of one vertex contains the entire image.

**Theorem 1.2 (Indexed copies).**

$$(U: Type*) (V: Type*) [\operatorname{Finite}\left(U\right)] [\operatorname{Finite}\left(V\right)] (G: \operatorname{SimpleGraph}\left(U\right)) (H: \operatorname{SimpleGraph}\left(V\right)) (X: Type*) \operatorname{Connected}\left(G\right) \Rightarrow \operatorname{homCount}\left(G, \operatorname{copies}\left(H, X\right)\right) = \operatorname{card}\left(X\right) \cdot \operatorname{homCount}\left(G, H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_copies` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A map chooses one copy index and a homomorphism to the base graph.

**Theorem 1.3 (Independent blowups).**

$$(U: Type*) (V: Type*) [\operatorname{Finite}\left(U\right)] (G: \operatorname{SimpleGraph}\left(U\right)) (H: \operatorname{SimpleGraph}\left(V\right)) (X: Type*) \operatorname{homCount}\left(G, \operatorname{blowup}\left(H, X\right)\right) = \operatorname{card}\left(X\right)^{\operatorname{card}\left(U\right)} \cdot \operatorname{homCount}\left(G, H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_blowup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Projection gives a base homomorphism. Each source vertex chooses its own copy of the projected vertex.

**Theorem 1.4 (Bound by all vertex maps).**

$$(U: Type*) (V: Type*) [\operatorname{Finite}\left(U\right)] [\operatorname{Finite}\left(V\right)] (G: \operatorname{SimpleGraph}\left(U\right)) (H: \operatorname{SimpleGraph}\left(V\right)) \operatorname{homCount}\left(G, H\right) \le \operatorname{card}\left(V\right)^{\operatorname{card}\left(U\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Forgetting adjacency is injective.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_blowup`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_copies`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_sum`
