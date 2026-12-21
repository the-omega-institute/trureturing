# Translation loss and subgroup stability

## Abstract

Small overlap at two shifts bounds the loss of their difference, and bounded loss on a symmetric generating set controls its entire generated subgroup.

Here S,T,A are finite subsets of ZMod n, a,b,t,x are group elements and K is natural. Results requiring finite ambient order take n positive. Let L denote shiftLoss, Q denote translate and R denote representations. The notation cl(A) means the additive subgroup closure of A.

**Definition 1.1 (Translate).**

$$Q(S,t)=\operatorname{image}(x\mapsto x+t,S)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.translate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Translation is the image under addition of the specified displacement.

**Theorem 1.2 (Membership in a translate).**

$$x\in Q(S,t)\iff x-t\in S$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.mem_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The backward translate is the inverse map.

**Theorem 1.3 (Translation preserves size).**

$$|Q(S,t)|=|S|$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.card_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Addition by a fixed element is injective.

**Theorem 1.4 (Composition of translations).**

$$Q(Q(S,a),b)=Q(S,a+b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.translate_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Associativity of addition composes the translations.

**Theorem 1.5 (Translation of a difference).**

$$Q(S\setminus T,a)=Q(S,a)\setminus Q(T,a)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.translate_sdiff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The same bijection acts on both finite sets.

**Definition 1.6 (Translation loss).**

$$L(S,t)=|Q(S,t)\setminus S|$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.shiftLoss` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Since the two finite sets have equal size, this loss is half their symmetric-difference cardinality.

**Theorem 1.7 (Subadditive loss).**

$$L(S,a+b)\le L(S,a)+L(S,b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.shiftLoss_add_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

An element lost under a composite translation is accounted for in at least one of the component losses.

**Theorem 1.8 (Representations as overlap).**

$$(\forall x\in S,-x\in S)\implies R(S,t)=S\operatorname{inter} Q(S,t)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.representations_eq_inter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Negation closure identifies the reflected set with S.

**Theorem 1.9 (Small overlaps control differences).**

$$(\forall x\in S,-x\in S)\land n\le 2|S|\implies L(S,a-b)\le |R(S,a)|+|R(S,b)|$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.shiftLoss_sub_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Density at least one half makes both translated sets close to the complement of S whenever their overlaps are small.

**Theorem 1.10 (Uniform loss on the generated subgroup).**

$$0\in A\land(\forall a\in A,-a\in A)\land(\forall a\in A,L(S,a)\le K)\land b\in\operatorname{cl}(A)\implies\exists q\in\mathbb{N},q|A|<3|\operatorname{cl}(A)|\land L(S,b)\le Kq$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.subgroup_shiftLoss_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

A shortest walk in the Cayley step graph has disjoint translated neighborhoods along every third vertex. This bounds its length by the subgroup size relative to the step set. Subadditivity then bounds the loss of the endpoint.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.card_translate`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.mem_translate`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.representations_eq_inter`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.shiftLoss`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.shiftLoss_add_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.shiftLoss_sub_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.subgroup_shiftLoss_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.translate`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.translate_sdiff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability.translate_translate`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs](CirculantRainbowPairs.md)
