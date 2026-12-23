# Rainbow coloring of cyclic shifts

## Abstract

A canonical coordinate for each inverse class reduces the original edge-coloring predicate to a two-generator test for every missing displacement.

Let n be positive, x,y,t belong to ZMod n, and S be a finite subset of ZMod n. Each residue uses its least nonnegative integer representative, denoted val. R is representations from CirculantRainbowPairs. The symbol i denotes signIndex.

**Definition 1.1 (Canonical inverse-class coordinate).**

$$i(x)=\min(\operatorname{val}(x),\operatorname{val}(-x))\in\operatorname{Fin}(n)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction.signIndex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The chosen coordinate is a member of Fin n because both representative values are less than n.

**Theorem 1.2 (Negation invariance).**

$$i(-x)=i(x)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction.signIndex_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Taking the negative interchanges the two inputs of the minimum.

**Theorem 1.3 (Exact inverse classes).**

$$i(x)=i(y)\iff x=y\lor x=-y$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction.signIndex_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Equality of the chosen residue values gives either equality or inverse equality using injectivity of ZMod.val.

**Theorem 1.4 (Equivalent missing-shift test).**

$$\neg(0\in S)\land(\forall x\in S,-x\in S)\implies (\operatorname{GeneratorBasedRC2}(S)\iff \exists k:\operatorname{Fin}(n)\to\operatorname{Fin}(2),\forall t\in\operatorname{ZMod}(n),t\neq 0\implies \neg(t\in S)\implies\exists x\in R(S,t),k(i(x))\neq k(i(t-x)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction.generatorBasedRC2_iff_shift_coloring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The frozen original predicate requires a symmetric edge coloring, a constant color on generator translates and a two-edge rainbow route for distinct nonadjacent endpoints. Translation reduces the route from u to v to displacement v minus u. The forward direction reads colors at zero, and the reverse direction colors by the inverse class of the edge difference.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction.generatorBasedRC2_iff_shift_coloring`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction.signIndex`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction.signIndex_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction.signIndex_neg`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation](BaratBoyadzhiyskaFreschiQuestion67Refutation.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs](CirculantRainbowPairs.md)
