# The finite induced basis conjecture fails relative induced heredity

## Abstract

An induced pair of edge-maximal triangle-free graphs refutes the whole finite induced-forbidden-family characterization of the D4 class.

The source is Conjecture 5.2, Section 5.1, page 37 of Strong Brandt–Thomassé Theorems, arXiv:2406.10745v1. Definition 1.1, page 3, counts positions, including repetitions. The universe in the following formulas is arbitrary and fixed; Type denotes that universe. Finite is mere finiteness, not a chosen enumeration. A finite family can have arbitrary heterogeneous finite vertex carriers, including empty carriers, and its index type may be empty.

**Definition 1.1 (The whole conjecture).**

$$\mathrm{claim} = \left(\exists I \in \mathrm{Type},\; (\mathrm{Finite}\left(I\right)) \land (\exists V \in (I) \to (\mathrm{Type}),\; (\forall i \in I,\; \mathrm{Finite}\left(\mathrm{V}\left(i\right)\right)) \land (\exists F \in \left(\forall i \in I,\; \mathrm{SimpleGraph}\left(\mathrm{V}\left(i\right)\right)\right),\; \forall W \in \mathrm{Type},\; (\mathrm{Finite}\left(W\right)) \Rightarrow (\forall G \in \mathrm{SimpleGraph}\left(W\right),\; (2 \le \mathrm{card}\left(W\right)) \Rightarrow (((\mathrm{CliqueFree}\left(G, 3\right)) \land (\forall H \in \mathrm{SimpleGraph}\left(W\right),\; ((\mathrm{CliqueFree}\left(H, 3\right)) \land (\forall a \in W,\; \forall b \in W,\; (\mathrm{Adj}\left(G, a, b\right)) \Rightarrow (\mathrm{Adj}\left(H, a, b\right)))) \Rightarrow (\forall a \in W,\; \forall b \in W,\; (\mathrm{Adj}\left(H, a, b\right)) \Rightarrow (\mathrm{Adj}\left(G, a, b\right))))) \Rightarrow ((\forall j \in \mathbb{N},\; ((1 \le j) \land (j \le 4)) \Rightarrow (\forall s \in (\mathrm{Fin}\left(3 \cdot j\right)) \to (W),\; \exists y \in W,\; j + 1 \le \mathrm{card}\left(\{p: \mathrm{Fin}\left(3 \cdot j\right) | \mathrm{Adj}\left(G, y, \mathrm{s}\left(p\right)\right)\}\right))) \Leftrightarrow (\forall i \in I,\; \neg (\exists f \in (\mathrm{V}\left(i\right)) \to (W),\; (\mathrm{Injective}\left(f\right)) \land (\forall a \in \mathrm{V}\left(i\right),\; \forall b \in \mathrm{V}\left(i\right),\; (\mathrm{Adj}\left(\mathrm{F}\left(i\right), a, b\right)) \Leftrightarrow (\mathrm{Adj}\left(G, \mathrm{f}\left(a\right), \mathrm{f}\left(b\right)\right))))))))))\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.claim` (`✓ std3`).

*Citation.* Tomasz Łuczak, Joanna Polcyn, and Christian Reiher (2024). *Strong Brandt–Thomassé Theorems*. DOI: [10.48550/arXiv.2406.10745](https://doi.org/10.48550/arXiv.2406.10745). URL: <https://arxiv.org/abs/2406.10745v1>.

*Commentary.*

The family is chosen before every finite ambient carrier W and simple graph G. Maximal means maximal under edge inclusion among triangle-free graphs on this same W, not maximum edge cardinality. CliqueFree G 3 is triangle-freeness. SimpleGraph supplies symmetric irreflexive adjacency, so there are no loops or parallel edges. The formula expands HasD G 4 and the induced embedding relation; Lean reuses the generic HasD definition and Mathlib's adjacency-preserving-and-reflecting embedding. Reversing the two adjacency arguments in HasD has no effect because adjacency is symmetric.

The sequence is a map from Fin (3j), with repetitions allowed, and its filtered index set counts positions rather than distinct vertices. An induced embedding is an injective vertex map reflecting as well as preserving adjacency. There is no order cap, connectedness assumption, nonempty forbidden-member requirement or restriction to maximal forbidden graphs. The original claim's family is finite; the induced-pair contradiction below in fact does not need that finiteness.

**Theorem 1.2 (Literal negation of the whole conjecture).**

$$\neg (\mathrm{claim})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tomasz Łuczak, Joanna Polcyn, and Christian Reiher (2024). *Strong Brandt–Thomassé Theorems*. DOI: [10.48550/arXiv.2406.10745](https://doi.org/10.48550/arXiv.2406.10745). URL: <https://arxiv.org/abs/2406.10745v1>.

*Commentary.*

Label the thirteen vertices 0,1,2,3,4,a,u,b,v,c,w,x,y. The inner edges are 02,03,13,14,24. Add the cycle a-v-c-u-b-w-a, all edges from {0,1} to {a,u}, from {2,3} to {b,v}, and from {4} to {c,w}. Finally add exactly xy,xa,xb,xc,yu,yv,yw. This is K. The graph G is the induced deletion of x and y. Lean defines the edge relation from this list and checks both graphs' triangle-freeness and that every distinct nonadjacent pair has a common neighbor. Adding any missing edge thus creates a triangle, establishing edge-maximality on each graph's unchanged carrier.

In G the six-position sequence a,v,c,u,b,w has exactly two adjacent positions at every vertex, as computed from the actual Lean definitions. It violates the j=2 clause, so G fails D4. For K use integer weights in the displayed vertex order (1,3,3,1,3,4,4,4,4,3,3,1,1). Lean recomputes that their sum is 35 and every full open neighborhood has weight 12. For any j>=1 and any length-3j sequence, double counting weighted adjacent positions gives 36j. If every vertex saw at most j positions the same sum would be at most 35j, a contradiction. This proves every positive-j sequence clause, hence D4, without importing the source's structural classification as an axiom.

Assume any family satisfying the whole equivalence. Since K satisfies D4, every family member fails to induced-embed into K. An induced embedding into G would compose with the actual induced inclusion G into K, so every family member also fails to induced-embed into G. The reverse direction of the asserted equivalence would give D4 for G, contradicting its six-position sequence. This handles all possible families at once, including empty families and zero-vertex members; it is not a test of a proposed obstruction list.

The failure is relative induced heredity: both graphs lie in the maximal triangle-free ambient class, yet D4 fails on its induced member G. No induced-forbidden-family characterization, finite or otherwise, can distinguish such a pair in the asserted direction. Theorem 1.2 of arXiv:2406.10745v1 classifies the positive graphs as appropriate nonempty-fiber Andrásfai or Vega blow-ups; that source theorem is unaffected and is not used as a proof dependency here. The journal text has not been independently compared, so no journal-version statement is asserted. This result does not concern Conjectures 5.3 or 5.4.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation](ClebschSequenceSeparation.md)
