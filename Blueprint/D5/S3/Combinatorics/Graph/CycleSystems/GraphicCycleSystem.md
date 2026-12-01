# Cycle systems on finite simple graphs

## Abstract

Graphic circuits are edge sets of closed walks satisfying Mathlib's IsCycle predicate.

**Definition 1.1 (Graphic circuits).**

$$\forall (V: \operatorname{Type}) [\operatorname{DecidableEq}\left(V\right)] (G: \operatorname{SimpleGraph}\left(V\right)), \forall (C: \operatorname{Finset}\left(\operatorname{Sym2}\left(V\right)\right)), \operatorname{Circuit}\left(G, C\right) \iff \exists (v: V) (p: G.\operatorname{Walk}\left(v, v\right)), p.\operatorname{IsCycle} \land p.\operatorname{edges}.\operatorname{toFinset} = C$$

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.Circuit` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

Each edge is an unordered pair of vertices. A circuit is the set of edges of a simple closed cycle in the graph.

**Definition 1.2 (Unions of circuits).**

$$\forall (V: \operatorname{Type}) [\operatorname{DecidableEq}\left(V\right)] (G: \operatorname{SimpleGraph}\left(V\right)), \forall (A: \operatorname{Finset}\left(\operatorname{Sym2}\left(V\right)\right)), \operatorname{IsUnionOfCircuits}\left(G, A\right) \iff \forall (e: \operatorname{Sym2}\left(V\right)), e \in A \to \exists (C: \operatorname{Finset}\left(\operatorname{Sym2}\left(V\right)\right)), C \subseteq A \land \operatorname{Circuit}\left(G, C\right) \land e \in C$$

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.IsUnionOfCircuits` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

Every edge of the set belongs to a circuit contained in that set.

**Definition 1.3 (Unique union).**

$$\forall (E: \operatorname{Type}), \forall (F: \operatorname{Finset}\left(\operatorname{Finset}\left(E\right)\right)), \operatorname{UniqueUnion}\left(F\right) = \{e: E \mid \exists! (A: \operatorname{Finset}\left(E\right)), A \in F \land e \in A\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.UniqueUnion` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

An edge belongs to the unique union of a finite family exactly when it belongs to exactly one member.

**Definition 1.4 (Graphic corank).**

$$\forall (V: \operatorname{Type}) (G: \operatorname{SimpleGraph}\left(V\right)), \operatorname{corank}\left(G\right) = \operatorname{Nat}.\operatorname{card}\left(G.\operatorname{edgeSet}\right) + \operatorname{Nat}.\operatorname{card}\left(G.\operatorname{ConnectedComponent}\right) - \operatorname{Nat}.\operatorname{card}\left(V\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.corank` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

The graph corank uses the natural cardinalities of its edge set, connected components and vertex type. The subtraction is natural-number subtraction.

**Definition 1.5 (Cycle systems).**

$$\forall (V: \operatorname{Type}) [\operatorname{DecidableEq}\left(V\right)] (G: \operatorname{SimpleGraph}\left(V\right)), \forall (F: \operatorname{Finset}\left(\operatorname{Finset}\left(\operatorname{Sym2}\left(V\right)\right)\right)), \begin{aligned}\operatorname{IsCycleSystem}\left(G, F\right)&\iff F.\operatorname{card} = \operatorname{corank}\left(G\right)\\&\quad\land (\forall (A: \operatorname{Finset}\left(\operatorname{Sym2}\left(V\right)\right)), A \in F \to \operatorname{IsUnionOfCircuits}\left(G, A\right))\\&\quad\land (\forall (S: \operatorname{Finset}\left(\operatorname{Finset}\left(\operatorname{Sym2}\left(V\right)\right)\right)), S \subseteq F \to S.\operatorname{Nonempty} \to \exists (C: \operatorname{Finset}\left(\operatorname{Sym2}\left(V\right)\right)), \operatorname{Circuit}\left(G, C\right) \land (C: \operatorname{Set}\left(\operatorname{Sym2}\left(V\right)\right)) \subseteq \operatorname{UniqueUnion}\left(S\right))\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.IsCycleSystem` (`✓ std3`).

*Citation.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

The family is an unordered finite set of edge sets. Each member is a union of circuits, and the family has size equal to the corank. For every nonempty subfamily its unique union contains a circuit. These are Definitions 3.1 and 3.3 applied to the graphic matroid.

**Definition 1.6 (Type of cycle systems).**

$$\forall (V: \operatorname{Type}) [\operatorname{DecidableEq}\left(V\right)] (G: \operatorname{SimpleGraph}\left(V\right)), \operatorname{CycleSystems}\left(G\right) = \{F: \operatorname{Finset}\left(\operatorname{Finset}\left(\operatorname{Sym2}\left(V\right)\right)\right) // \operatorname{IsCycleSystem}\left(G, F\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.CycleSystems` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

The subtype retains each finite family of edge sets that satisfies the cycle-system predicate.

**Definition 1.7 (Number of cycle systems).**

$$\forall (V: \operatorname{Type}) [\operatorname{DecidableEq}\left(V\right)] (G: \operatorname{SimpleGraph}\left(V\right)), \operatorname{cycleSystemCount}\left(G\right) = \operatorname{Nat}.\operatorname{card}\left(\operatorname{CycleSystems}\left(G\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.cycleSystemCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson and Lixing Yi (2025). *Cycle systems, coparking functions, and h-vectors of matroids*. DOI: [10.48550/arXiv.2509.11460](https://doi.org/10.48550/arXiv.2509.11460). URL: <https://arxiv.org/html/2509.11460v1#S6.Thmthm5.p1.1>.

*Commentary.*

Count the families on the fixed vertex set. The same family with its members listed in a different order counts once. Distinct edge-set families related by a graph automorphism remain distinct.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.Circuit`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.CycleSystems`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.IsCycleSystem`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.IsUnionOfCircuits`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.UniqueUnion`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.corank`
- Truth anchor: `D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem.cycleSystemCount`
