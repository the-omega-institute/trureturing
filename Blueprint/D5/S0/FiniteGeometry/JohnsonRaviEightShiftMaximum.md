# Johnson–Ravi's eight-shift maximum

## Abstract

The sharp ordered additive triple count for eight shifts in a ternary vector space.

**Theorem 1.1 (The greatest attainable eight-shift count).**

$$\forall n: \mathbb{N}, \forall t: \mathbb{N}, \forall r: \mathbb{N}, 2 \leq n \land t < 3^n \land r = \operatorname{mod}\left(t, 9\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = 8 \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, 8 (t - r) + r^2 - \max (0, r - 3, 2 \times r - 9)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.result_eight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For every n at least two and natural t < 3^n, the theorem gives the maximum ordered triple count with eight shifts, including t = 0 and t divisible by nine.

CountTriples counts the ordered triples (a,b,b') in A times B times B with a+b=b'. The greatest-element assertion includes an attaining pair of sets and the upper bound for every admissible pair.

Zero, three opposite pairs and one additional signed shift bound the score. In rank two the nine shift scores sum to the square of the plane occupancy. The single omitted shift scores at least max(0,m-3,2m-9) at occupancy m.

In a mixed rank-three coset, two paired directions preserve three plane slices. The paired transverse shift and the distinct signed shift give weight two to one advancing translation and weight one to another. If adjacent slices both have size one or both have size eight, the two translations cannot both match the entire slice. Otherwise their difference would preserve a singleton or its singleton complement. The resulting penalty of at least one combines with the five-shift slice deficits in the occupancy bound.

In rank four, three opposite pairs act within cube slices and the single remaining shift cycles them. The sharp seven-shift theorem bounds each cube. Matching across slices contributes at most the sum of their pairwise minimum occupancies. The resulting deficit is at least the sum of the seven-shift deficits plus the largest occupancy minus the smallest, which dominates the required eight-shift residue deficit.

Cyclic subadditivity combines the coset deficits for the upper bound. Full plane cosets and a partial coset of consecutive full rows and one partial row attain it by omitting one vertical shift.

**Theorem 1.2 (Coordinates for three independent shifts).**

$$\forall n: \mathbb{N}, \forall u, v, w: \operatorname{Ambient}\left(n\right), \operatorname{LinearIndependent}\left(F, [u, v, w]\right) \implies \exists W: \operatorname{Submodule}\left(F, \operatorname{Ambient}\left(n\right)\right), \exists e: \operatorname{LinearEquiv}\left(F, \operatorname{Ambient}\left(n\right), \operatorname{Cube} \times W\right), e(u) = (\operatorname{cubeFirst}, 0) \land e(v) = (\operatorname{cubeSecond}, 0) \land e(w) = (\operatorname{cubeThird}, 0)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.exists_cube_eight_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Ambient(n) is the ternary vector space F^n. Cube is ((F × F) × F), and cubeFirst, cubeSecond and cubeThird are its three unit vectors.

**Definition 1.3 (Inserting an opposite pair).**

$$\operatorname{insertOppositePair}\left(S, u\right) = S \cup \{u,-u\}$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.insertOppositePair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let G be an additive group with decidable equality, S a finite subset of G and u an element of G. The operation inserts u and its negative into S.

**Theorem 1.4 (Negation closure after inserting an opposite pair).**

$$a \in \operatorname{insertOppositePair}\left(S, u\right) \implies -a \in \operatorname{insertOppositePair}\left(S, u\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.neg_mem_insertOppositePair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let G be an additive group with decidable equality, S a finite subset of G closed under negation and u and a elements of G. The implication gives closure after inserting the pair, even if its elements coincide or are in S.

**Theorem 1.5 (Summing after inserting an opposite pair).**

$$\sum_{{a \in \operatorname{insertOppositePair}\left(S, u\right)}} w(a) = w(u) + w(-u) + \sum_{{a \in S}} w(a)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.sum_insertOppositePair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let G be an additive group with decidable equality and S a finite subset of G. If both u and its negative are outside S and are distinct, the equation holds for every natural-valued score on G.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.exists_cube_eight_coordinates`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.insertOppositePair`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.neg_mem_insertOppositePair`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.result_eight`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviEightShiftMaximum.sum_insertOppositePair`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviSevenShiftMaximum](JohnsonRaviSevenShiftMaximum.md)
