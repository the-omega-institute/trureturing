# Failure mass of a cyclic shift

## Abstract

Independent random flips of inverse-class colors yield uniform bounds and stronger bounds on shifts complementing a symmetric baseline.

For positive n let S,T be finite subsets of ZMod n and t,x group elements. The functions base and k map Fin n to Fin 2, p is real, i is a coordinate, and c is a color. Write R for representations, Q for translate, I for signIndex, W for colorWeights, F for shiftFailure, B for baselineColor, M for eventMass, and U for the full cyclic group. The two weight identities hold for arbitrary natural n.

**Definition 1.1 (Independent flip weights).**

$$W(base,p,i,c)=\operatorname{if}(c=base(i),1-p,p)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.colorWeights` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

A coordinate keeps its baseline color with weight one minus p and switches to the other color with weight p.

**Theorem 1.2 (Nonnegative weights).**

$$0\le p\land p\le 1/2\implies \forall i,c,0\le W(base,p,i,c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.colorWeights_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Both possible values are nonnegative under the stated interval.

**Theorem 1.3 (Normalized weights).**

$$\forall i,\sum_{c\in\operatorname{Fin}(2)}W(base,p,i,c)=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.colorWeights_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

There are exactly two colors and their weights sum to one.

**Definition 1.4 (Failure to separate a missing shift).**

$$F(S,t,k)\iff\forall x\in R(S,t),k(I(x))=k(I(t-x))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.shiftFailure` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Every available two-step representation has equal colors on its two inverse classes.

**Theorem 1.5 (Failure bound from a disjoint packing).**

$$t\neq 0\land0\le p\land p\le 1/2\implies\exists d\in\mathbb{N},|R(S,t)|\le8d+2\land M(W(base,p),F(S,t))\le(1-p)^d\land((\forall x\in R(S,t),base(I(x))\neq base(I(t-x)))\implies M(W(base,p),F(S,t))\le(2p)^d)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.shiftFailure_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The same d counts disjoint inverse-class pairs from exists_pair_packing. Equal colors on independent pairs have total mass at most one minus p per pair, and at most twice p if the starting colors are opposite.

**Definition 1.6 (Set membership baseline).**

$$B(T,i)=\operatorname{if}(\operatorname{val}(i)\in T,1,0)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.baselineColor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The residue of i.val is taken in ZMod n.

**Theorem 1.7 (Complementing shifts separate baseline colors).**

$$(\forall x\in T,-x\in T)\land Q(T,t)=U\setminus T\implies B(T,I(x))\neq B(T,I(t-x))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.complement_baseline_opposite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The symmetric baseline has a single color on each inverse class. A complementing shift takes the first generator to a residue of opposite membership after negation.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.baselineColor`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.colorWeights`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.colorWeights_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.colorWeights_normalized`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.complement_baseline_opposite`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.shiftFailure`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure.shiftFailure_bound`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPeriod](CirculantRainbowPeriod.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowProbability](CirculantRainbowProbability.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowReduction](CirculantRainbowReduction.md)
