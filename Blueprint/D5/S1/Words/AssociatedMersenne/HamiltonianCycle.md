# Hamiltonian cycles in associated Mersenne graphs

## Abstract

The associated Mersenne graphs have no spanning simple cycle at any word length.

**Definition 1.1 (Admissible labelled words).**

$$\forall n \in Nat,\; Vertex\left(n\right) = \{w: Fin\left(n\right) \to Bool \mid Admissible\left(w\right)\}$$

*Formalization.* `D5/S1/Words/AssociatedMersenne/HamiltonianCycle.Vertex` (`✓ std3`).

*Citation.* J. Wei and Y. Yang (2024). *Associated Mersenne graphs*. DOI: [10.48550/arXiv.2407.08237](https://doi.org/10.48550/arXiv.2407.08237). URL: <https://arxiv.org/abs/2407.08237v1>.

*Commentary.*

The vertices are Boolean words on the labelled positions of Fin n. Each circular run of ones is followed by a strictly longer circular run of zeros. The all-zero word is included. At length zero the empty word is the sole vertex.

**Definition 1.2 (The associated Mersenne graph).**

$$\forall n \in Nat,\; \forall u \in Vertex\left(n\right),\; \forall v \in Vertex\left(n\right),\; (graph\left(n\right)).Adj\left(u, v\right) \Leftrightarrow (\exists i \in Fin\left(n\right),\; CircularWords.flip\left(u.val, i\right) = v.val)$$

*Formalization.* `D5/S1/Words/AssociatedMersenne/HamiltonianCycle.graph` (`✓ std3`).

*Citation.* J. Wei and Y. Yang (2024). *Associated Mersenne graphs*. DOI: [10.48550/arXiv.2407.08237](https://doi.org/10.48550/arXiv.2407.08237). URL: <https://arxiv.org/abs/2407.08237v1>.

*Commentary.*

Flipping a single Boolean coordinate is equivalent to changing the word at exactly one position. Both endpoints are admissible words. At length zero there is no coordinate to flip, so the graph has no edges.

**Theorem 1.3 (No Hamiltonian cycle at any word length).**

$$\forall n \in Nat,\; \forall v \in Vertex\left(n\right),\; \forall p \in (graph\left(n\right)).Walk\left(v, v\right),\; p.IsCycle \Rightarrow \left(\neg p.tail.IsHamiltonian\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/AssociatedMersenne/HamiltonianCycle.no_hamiltonian_cycle` (`✓ std3`). ∎

*Resolves.* `Problems/wei-yang-2024-associated-mersenne-hamiltonian-cycle` (proved) by `D5/S1/Words/AssociatedMersenne/HamiltonianCycle.no_hamiltonian_cycle`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wei-yang-2024-associated-mersenne-hamiltonian-cycle","declaration_gid":"D5/S1/Words/AssociatedMersenne/HamiltonianCycle.no_hamiltonian_cycle","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* J. Wei and Y. Yang (2024). *Associated Mersenne graphs*. DOI: [10.48550/arXiv.2407.08237](https://doi.org/10.48550/arXiv.2407.08237). URL: <https://arxiv.org/abs/2407.08237v1>.

*Commentary.*

This answers the cycle clause of Wei and Yang's Question 6.1 in arXiv:2407.08237v1, Section 6, page 17. At every word length, the tail of any closed walk that is a simple cycle fails to visit every vertex exactly once.

At length zero every closed walk is the length-zero walk at the empty word. A simple cycle has length at least three.

At lengths one and two the zero word has degree zero. At lengths three and four a singleton word has degree one. Every vertex on a spanning simple cycle would have two distinct cycle neighbors.

For larger lengths, let r be the integer part of (n minus 1) divided by 2. Each labelled length-r run has degree two by the one-run degree formula. Its two neighbors are the length-(r minus 1) runs obtained by deleting its endpoints. These neighbors alternate with the length-r runs to form a simple cycle of length 2n. The two incident edges at each long run are forced, and the two forced edges incident to each short run also exhaust its available cycle edges. The all-zero word lies outside this set, so the forced cycle cannot span the graph.

## References

- Truth anchor: `D5/S1/Words/AssociatedMersenne/HamiltonianCycle.Vertex`
- Truth anchor: `D5/S1/Words/AssociatedMersenne/HamiltonianCycle.graph`
- Truth anchor: `D5/S1/Words/AssociatedMersenne/HamiltonianCycle.no_hamiltonian_cycle`
- Dependency: [D5/S1/Words/AssociatedMersenne/SingleRunDegrees](SingleRunDegrees.md)
