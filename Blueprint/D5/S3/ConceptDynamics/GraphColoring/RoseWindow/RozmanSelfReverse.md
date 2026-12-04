# Self-reverse distance magic labelings in Rose window family (iii)

## Abstract

No Rose window graph satisfying the congruence in Rozman's Section 5.3 admits a self-reverse distance magic labeling.

**Theorem 1.1 (Nonexistence in both progressions).**

$$\begin{gathered}\forall m: \mathbb{N}, \varepsilon: \mathbb{Z}, (\varepsilon=1 \lor \varepsilon=-1) \Rightarrow\\m \equiv 2\varepsilon \pmod{8} \Rightarrow\\\neg \exists \ell: V\left(m\right) \equiv L\left(m\right), (\forall x: V\left(m\right), \sum_{y \in N\left(m, \varepsilon, x\right)} \ell\left(y\right) = 0) \land\\(\forall x,y: V\left(m\right), A\left(m, \varepsilon, T\left(\ell, x\right), T\left(\ell, y\right)\right) \Leftrightarrow A\left(m, \varepsilon, x, y\right))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse.no_paper_self_reverse_labeling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ksenija Rozman (2026). *Self-reverse distance magic labelings of tetravalent graphs*. URL: <https://arxiv.org/html/2612.00348v1#S5.SS3>.

*Commentary.*

Write n = 12m, with V the two layers indexed by the integers modulo n. The graph G has the edges uᵢ–uᵢ₊₁, vᵢ–vᵢ₊ᵣ, uᵢ–vᵢ and vᵢ–uᵢ₊ₐ, where a = 3m + 2ε and r = 3m − ε. L is the set of all odd integers from 1 − 2n through 2n − 1. N is the open neighborhood and A is adjacency in G. For a bijection l from V to L the permutation T sends x to the vertex with label −l(x).

The sign chooses one of the two progressions from §5.3, m = 8k + 2 for ε = 1 and m = 8k + 6 for ε = −1, with k ≥ 0 in both cases. The congruence forces m > 0 and gives the odd cover used in the proof. This includes R₂₄(8, 5), for which Rozman reports ordinary nonexistence. Ordinary distance magic existence for the other graphs remains open here, as does the broader classification in Problem 5.14.

The graph isomorphism reduces each case to an odd cover of the graph with 24 cyclic indices. Walk invariants bound the full automorphism group, and the action on the cover yields four conjugacy representatives for its fixed-point-free involutions. The half-turn contradicts the integer neighborhood equations. The other three representatives force packets whose signed residue counts at moduli 8, 16 and 32 are incompatible with a bijection onto L.

## References

- Truth anchor: `D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse.no_paper_self_reverse_labeling`
