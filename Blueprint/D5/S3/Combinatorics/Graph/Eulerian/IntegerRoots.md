# Integer roots of digraph Eulerian polynomials

## Abstract

Digraph Eulerian polynomials have no integer roots outside zero and minus one.

Question 6.5 of Kyle Celano, Nicholas Sieger and Sam Spiro asks whether a finite digraph can have an integer Eulerian root outside zero and minus one. The question is on page 34 of the versioned preprint. <https://arxiv.org/pdf/2309.07240v2#page=34> · <https://doi.org/10.5070/C65165026>

**Definition 1.1 (Eulerian evaluation).**

$$\forall (V: Type) [\operatorname{Fintype}(V)] (E: \operatorname{Finset}(V \times V)) (t: \mathbb{Z}), \operatorname{eulerianEval}(E, t) = \sum_{\sigma: V \equiv \operatorname{Fin}(\operatorname{card}(V))} t^{\lvert\{a \in E | \sigma(a.2) < \sigma(a.1)\}\rvert}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.eulerianEval` (`✓ std3`).

*Citation.* Kyle Celano; Nicholas Sieger; Sam Spiro (2025). *Eulerian polynomials for digraphs*. DOI: [10.5070/C65165026](https://doi.org/10.5070/C65165026). URL: <https://arxiv.org/abs/2309.07240v2>.

*Commentary.*

The sum ranges over actual bijections σ from the vertex type to Fin(card(V)). Each exponent counts the arcs whose head label is strictly smaller than its tail label. The paper uses labels from 1 through card(V). Adding one preserves their order, and transporting vertices along a bijection carries both labelings and ordered arcs. The arc finset represents each ordered arc once and permits both directions.

**Definition 1.2 (The witness asked for in Question 6.5).**

$$\operatorname{claim} \iff \exists (n: \mathbb{N}) (E: \operatorname{Finset}(\operatorname{Fin}(n) \times \operatorname{Fin}(n))) (t: \mathbb{Z}), (\forall a \in E, a.1 \neq a.2) \land t \neq 0 \land t \neq -1 \land \operatorname{eulerianEval}(E, t) = 0$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.claim` (`✓ std3`).

*Citation.* Kyle Celano; Nicholas Sieger; Sam Spiro (2025). *Eulerian polynomials for digraphs*. DOI: [10.5070/C65165026](https://doi.org/10.5070/C65165026). URL: <https://arxiv.org/abs/2309.07240v2>.

*Commentary.*

The proposition asks for a loopless arc set and an integer evaluation that vanishes outside the two allowed values. The vertex count ranges over all natural numbers, including zero.

**Theorem 1.3 (Integer roots are confined to zero and minus one).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kyle Celano; Nicholas Sieger; Sam Spiro (2025). *Eulerian polynomials for digraphs*. DOI: [10.5070/C65165026](https://doi.org/10.5070/C65165026). URL: <https://arxiv.org/abs/2309.07240v2>.

*Commentary.*

Expand the labeling sum around 1. For an arc subset F of size j, let N count the labelings that make every arc in F descend. Its expansion term is N times the j-th power of t−1. The empty subset contributes n!. If F uses s vertices, each compatible relative order extends in n!/s! ways. Thus N times s! equals n! times the number of compatible relative orders, with s at most 2j.

For t at most −2, choose an odd prime p dividing 1−t, or choose p=2 when 1−t is divisible by four. For a nonempty subset with nonzero N, the strict factorial valuation bound gives vₚ(s!) < j vₚ(1−t). Each nonempty term is therefore divisible by the prime power with exponent vₚ(n!)+1, while n! is nonzero modulo that power. At positive integers the sum is positive. At order zero it equals one.

Lean checks the all-orders proof against pinned Mathlib. The declaration is unfrozen.

The registered event in issue #36968 asks for a witness on exactly six vertices. The all-orders theorem applies at n=6. The separate exhaustive computation covered 21,480 orientation isomorphism classes after factoring out antiparallel pairs. <https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297339348> · <https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297589240>

The factorial congruence proof is publicly recorded in issue #36968. The bounded citation search documented in the literature note found no earlier settlement. Publication priority remains unverified. <https://github.com/the-omega-institute/trureturing/issues/36968#issuecomment-7297588892>

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.eulerianEval`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.result`
