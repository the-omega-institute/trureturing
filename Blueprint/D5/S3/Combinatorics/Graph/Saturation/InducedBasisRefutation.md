# The finite induced basis conjecture fails relative induced heredity

## Abstract

An induced pair of edge-maximal triangle-free graphs refutes the whole finite induced-forbidden-family characterization of the D4 class.

The source is Conjecture 5.2, Section 5.1, page 37 of Strong Brandt–Thomassé Theorems, arXiv:2406.10745v1. Definition 1.1, page 3, counts positions, including repetitions. The displayed finite-cardinal normal form chooses a natural family size t, a separate natural vertex count n(i) for every i in Fin t, and a graph F(i) on Fin n(i), before every natural ambient order m and graph G on Fin m. Every natural order is quantified, without a bound. The family size and every member's vertex count may be zero.

**Definition 1.1 (The whole conjecture).**

$$\mathrm{claim} = \left(\exists t \in \mathbb{N},\; \exists n \in (\mathrm{Fin}\left(t\right)) \to (\mathbb{N}),\; \exists F \in \left(\forall i \in \mathrm{Fin}\left(t\right),\; \mathrm{SimpleGraph}\left(\mathrm{Fin}\left(\mathrm{n}\left(i\right)\right)\right)\right),\; \forall m \in \mathbb{N},\; \forall G \in \mathrm{SimpleGraph}\left(\mathrm{Fin}\left(m\right)\right),\; (2 \le m) \Rightarrow (((\mathrm{CliqueFree}\left(G, 3\right)) \land (\forall H \in \mathrm{SimpleGraph}\left(\mathrm{Fin}\left(m\right)\right),\; ((\mathrm{CliqueFree}\left(H, 3\right)) \land (\forall a \in \mathrm{Fin}\left(m\right),\; \forall b \in \mathrm{Fin}\left(m\right),\; (\mathrm{Adj}\left(G, a, b\right)) \Rightarrow (\mathrm{Adj}\left(H, a, b\right)))) \Rightarrow (\forall a \in \mathrm{Fin}\left(m\right),\; \forall b \in \mathrm{Fin}\left(m\right),\; (\mathrm{Adj}\left(H, a, b\right)) \Rightarrow (\mathrm{Adj}\left(G, a, b\right))))) \Rightarrow ((\forall j \in \mathbb{N},\; ((1 \le j) \land (j \le 4)) \Rightarrow (\forall s \in (\mathrm{Fin}\left(3 \cdot j\right)) \to (\mathrm{Fin}\left(m\right)),\; \exists y \in \mathrm{Fin}\left(m\right),\; j + 1 \le \mathrm{card}\left(\{p: \mathrm{Fin}\left(3 \cdot j\right) | \mathrm{Adj}\left(G, y, \mathrm{s}\left(p\right)\right)\}\right))) \Leftrightarrow (\forall i \in \mathrm{Fin}\left(t\right),\; \neg (\exists f \in (\mathrm{Fin}\left(\mathrm{n}\left(i\right)\right)) \to (\mathrm{Fin}\left(m\right)),\; (\mathrm{Injective}\left(f\right)) \land (\forall a \in \mathrm{Fin}\left(\mathrm{n}\left(i\right)\right),\; \forall b \in \mathrm{Fin}\left(\mathrm{n}\left(i\right)\right),\; (\mathrm{Adj}\left(\mathrm{F}\left(i\right), a, b\right)) \Leftrightarrow (\mathrm{Adj}\left(G, \mathrm{f}\left(a\right), \mathrm{f}\left(b\right)\right)))))))\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.claim` (`✓ std3`).

*Citation.* Tomasz Łuczak, Joanna Polcyn, and Christian Reiher (2024). *Strong Brandt–Thomassé Theorems*. DOI: [10.48550/arXiv.2406.10745](https://doi.org/10.48550/arXiv.2406.10745). URL: <https://arxiv.org/abs/2406.10745v1>.

*Commentary.*

The family is chosen before every finite ambient graph. Maximal means maximal under edge inclusion among triangle-free graphs on this same Fin m, not maximum edge cardinality. CliqueFree G 3 is triangle-freeness. SimpleGraph supplies symmetric irreflexive adjacency, so there are no loops or parallel edges. The formula expands HasD G 4 and the induced embedding relation; Lean reuses the generic HasD definition and Mathlib's adjacency-preserving-and-reflecting embedding. Reversing the two adjacency arguments in HasD has no effect because adjacency is symmetric.

The private theorem carrier_normal_form proves both directions of equivalence with the original statement on arbitrary finite carriers at each arbitrary universe. Choose a bijection of the finite family index set with Fin t, and independently choose a bijection of each member's carrier with Fin n(i). For an arbitrary ambient carrier W choose its finite-cardinal bijection as well. Pulling back adjacency along these bijections gives graph isomorphisms. Sequence maps correspond position by position, so repeats and their neighbor-position counts are preserved. Induced embeddings compose with the member and ambient isomorphisms in both directions. Triangle-freeness is invariant under isomorphism, and pulling back every containing triangle-free graph preserves and reflects edge inclusion, so maximality remains on the same carrier. Conversely lift each Fin carrier into the arbitrary universe and use its down equivalence. These constructions include empty index sets and zero-vertex carriers; they give the full quantified equivalence, not a restriction to small graphs.

The sequence is a map from Fin (3j), with repetitions allowed, and its filtered index set counts positions rather than distinct vertices. An induced embedding is an injective vertex map reflecting as well as preserving adjacency. There is no order cap, connectedness assumption, nonempty forbidden-member requirement or restriction to maximal forbidden graphs. The original claim's family is finite; the induced-pair contradiction below in fact does not need that finiteness.

**Theorem 1.2 (Literal negation of the whole conjecture).**

$$\neg (\mathrm{claim})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/luczak-polcyn-reiher-conjecture-5-2` (refuted) by `D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"luczak-polcyn-reiher-conjecture-5-2","declaration_gid":"D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.result","resolution_kind":"refuted"} -->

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
