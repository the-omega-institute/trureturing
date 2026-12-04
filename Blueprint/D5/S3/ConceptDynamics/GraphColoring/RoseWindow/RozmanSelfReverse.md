# Self-reverse distance magic labelings in Rose window family (iii)

## Abstract

No Rose window graph in Rozman's family (iii) admits a self-reverse distance magic labeling.

**Theorem 1.1 (Nonexistence throughout family (iii)).**

$$\begin{gathered}\forall m: \mathbb{N}, \varepsilon: \mathbb{Z}, 0 < m \Rightarrow\\(\varepsilon=1 \lor \varepsilon=-1) \Rightarrow\\\neg \exists \ell: V\left(m\right) \equiv L\left(m\right), (\forall x: V\left(m\right), \sum_{y \in N\left(m, \varepsilon, x\right)} \ell\left(y\right) = 0) \land\\(\forall x,y: V\left(m\right), A\left(m, \varepsilon, T\left(\ell, x\right), T\left(\ell, y\right)\right) \Leftrightarrow A\left(m, \varepsilon, x, y\right))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse.no_paper_self_reverse_labeling` (`✓ std3`). ∎

*Resolves.* `Problems/rozman-2026-rose-window-self-reverse` (proved) by `D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse.no_paper_self_reverse_labeling`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rozman-2026-rose-window-self-reverse","declaration_gid":"D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse.no_paper_self_reverse_labeling","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ksenija Rozman (2026). *Self-reverse distance magic labelings of tetravalent graphs*. URL: <https://arxiv.org/html/2612.00348v1#S5.SS3>.

*Commentary.*

Write n = 12m, with V the two layers indexed by the integers modulo n. The graph G has the edges uᵢ–uᵢ₊₁, vᵢ–vᵢ₊ᵣ, uᵢ–vᵢ and vᵢ–uᵢ₊ₐ, where a = 3m + 2ε and r = 3m − ε. L is the set of all odd integers from 1 − 2n through 2n − 1. N is the open neighborhood and A is adjacency in G. For a bijection l from V to L the permutation T sends x to the vertex with label −l(x).

The proof of the necessary congruence applies to every ordinary labeling. Its rim and hub sequences are odd and periodic, and injectivity makes antipodal rim labels distinct. Eliminating one layer gives an antiperiodic recurrence for the antipodal half-difference. A nonzero half-difference requires q ≡ 6 modulo 24 for q = 3εm, equivalently m ≡ 2ε modulo 8.

The surviving progressions are m = 8k + 2 for ε = 1 and m = 8k + 6 for ε = −1, with k ≥ 0. Rozman reports ordinary nonexistence for R₂₄(8, 5). Ordinary distance magic existence for the other surviving graphs remains open here, as does the broader classification in Problem 5.14.

The congruence gives an odd cover of the graph with 24 cyclic indices. The covering projection uses the local neighbor bijections and uniform fibres of IsCover. Walk invariants bound the full automorphism group, and the cover action yields four conjugacy representatives for fixed-point-free involutions. Half-turn sign reversal would force three odd rim labels to sum to zero. The other three representatives force packets whose signed residue counts at moduli 8, 16 and 32 are incompatible with a bijection onto L.

## References

- Truth anchor: `D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse.no_paper_self_reverse_labeling`
- Dependency: [D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination](../GraphCoverDomination.md)
