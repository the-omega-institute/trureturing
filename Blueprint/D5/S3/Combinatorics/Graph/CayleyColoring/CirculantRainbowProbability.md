# Finite independent color weights

## Abstract

Finite assignment weights have total mass one and factor on disjoint coordinate pairs, enabling a union bound for bad coloring events.

I and J are arbitrary finite types. The coordinate weights w map I × Fin 2 to the reals in curried form. Assignments k map I to Fin 2, events E and F are predicates on assignments, and an indexed family of events is denoted by E(j). Write W for assignmentWeight and M for eventMass.

**Definition 1.1 (Assignment weight).**

$$W(w,k)=\prod_{i\in I}w(i,k(i))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.assignmentWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The product extends over every coordinate, including the empty product.

**Definition 1.2 (Event mass).**

$$M(w,E)=\sum_{k:E(k)} W(w,k)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.eventMass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The sum ranges over all finite assignments satisfying E.

**Theorem 1.3 (Normalization).**

$$(\forall i,\sum_{c\in\operatorname{Fin}(2)}w(i,c)=1)\implies M(w,\operatorname{True})=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.total_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Summing the product over all assignments factors into the product of the coordinate sums.

**Theorem 1.4 (Monotonicity).**

$$(\forall i,c,0\le w(i,c))\land(\forall k,E(k)\implies F(k))\implies M(w,E)\le M(w,F)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.mass_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Inclusion of events and nonnegative summands give monotonicity.

**Theorem 1.5 (Avoiding all bad events).**

$$(\forall i,c,0\le w(i,c))\land(\forall i,\sum_c w(i,c)=1)\land\sum_{j\in J}M(w,E(j))<1\implies\exists k:I\to\operatorname{Fin}(2),\forall j,\neg E(j)(k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.exists_avoiding_events` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

If every assignment lay in a bad event, its weight would be counted at least once by the sum of event masses, contrary to normalization.

**Theorem 1.6 (Exact disjoint-pair factorization).**

$$(\forall i,\sum_c w(i,c)=1)\land\operatorname{Injective}(f)\implies M(w,k\mapsto\forall j,k(f(j,0))=k(f(j,1)))=\prod_{j\in J}\sum_{c\in\operatorname{Fin}(2)}w(f(j,0),c)w(f(j,1),c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.disjoint_pair_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Here f maps J × Fin 2 to I. Injectivity makes the selected pairs disjoint. Summing over unconstrained coordinates gives factors one, while the two coordinates of each constrained pair must take the same color.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.assignmentWeight`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.disjoint_pair_mass`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.eventMass`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.exists_avoiding_events`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.mass_mono`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability.total_mass`
