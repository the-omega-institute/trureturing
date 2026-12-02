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

For a fixed labeling, assign weight t−1 to each descending arc and zero to each other arc. Multiplying one plus the weight over all arcs gives the labeling’s monomial. Expanding the product and summing over labelings gives one term for each arc subset F of size j. The term is N times the j-th power of t−1, where N counts labelings under which every arc in F descends. The empty subset contributes n!.

Let S be the union of the tails and heads of F, and write s for its size. Extend a permutation of S to all vertices by fixing the complement, then precompose a full labeling with this permutation. For a fixed permutation, precomposition bijects the full labelings. For a fixed full labeling, replace its labels on S by their ranks in increasing order. Composing this rank bijection with the permutations of S runs through all relative orders on S and preserves the descent comparisons in the permuted labeling. Counting both ways gives N times s! equal to n! times the number of relative orders in which every arc of F descends. The endpoint bound gives s ≤ 2j.

For an integer t ≤ −2, use p=2 if four divides 1−t. Otherwise, remove a single factor of two when 1−t is even and take a prime divisor p of the remaining odd integer, which is at least three. For every nonempty F with N nonzero, the strict factorial bound (p−1)vₚ(s!) < s and s ≤ 2j give vₚ(s!) < j vₚ(1−t). The counting identity then makes the valuation of the term at least vₚ(n!)+1. Terms with N zero are divisible by the same prime power. Consequently the evaluation is congruent to n! modulo that power, and the residue is nonzero.

At a positive integer every monomial is positive and a finite vertex type admits a bijective labeling. The empty vertex type has a unique labeling and contributes one for every integer t. This rules out a witness at every finite order, including six.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.eulerianEval`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.result`
