# Rounding a set to subgroup cosets

## Abstract

Selecting whole cosets by strict majority yields a periodic set with a quantified edit cost.

Let n be positive, S,T be finite subsets of ZMod n, H an additive subgroup of ZMod n and x,a,b group elements. Q and L are translate and shiftLoss. The count N, rounded set B and edit distance E abbreviate cosetCount, majority and editCount.

**Definition 1.1 (Coset count).**

$$N(S,H,x)=|\operatorname{filter}(b\in H,x+b\in S)|$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.cosetCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The cardinality is the number of subgroup elements b whose translate by x belongs to S.

**Definition 1.2 (Strict coset majority).**

$$x\in B(S,H)\iff |H|<2N(S,H,x)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.majority` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Cosets with exactly half their elements in S are omitted.

**Theorem 1.3 (Periodicity and negation closure).**

$$(\forall x\in S,-x\in S)\implies(\forall a\in H,Q(B(S,H),a)=B(S,H))\land(\forall x\in B(S,H),-x\in B(S,H))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.majority_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The coset counts are constant on subgroup cosets and invariant under negation for symmetric S.

**Definition 1.4 (Edit count).**

$$E(S,T)=|S\setminus T|+|T\setminus S|$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.editCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

This counts the symmetric difference of the two finite sets.

**Theorem 1.5 (Average translation loss bounds edits).**

$$|H|E(S,B(S,H))\le 2\sum_{b\in H} L(S,-b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.majority_edit_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Every point that differs from its coset majority disagrees with at least half of its subgroup translates. Count these disagreements over all points and all subgroup elements.

**Theorem 1.6 (Cardinality of a periodic set).**

$$(\forall a\in H,Q(T,a)=T)\implies |H|\mid |T|$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.card_dvd_of_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

An invariant finite set is a union of entire cosets of H, each of size Nat.card H.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.card_dvd_of_invariant`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.cosetCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.editCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.majority`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.majority_edit_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowRounding.majority_invariant`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowStability](CirculantRainbowStability.md)
