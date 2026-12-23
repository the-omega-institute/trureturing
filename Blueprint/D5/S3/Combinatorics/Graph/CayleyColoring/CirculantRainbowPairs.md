# Packing two-generator representations

## Abstract

A cyclic shift has many two-step representations at high density and admits a packing of disjoint inverse-class supports.

Throughout, n is a positive natural number, S is a finite subset of ZMod n, and t and x belong to ZMod n. R and P denote representations and pairSupport from this module. Cardinality bars denote finite cardinality.

**Definition 1.1 (Ordered representations).**

$$x \in R(S,t) \iff x \in S \land t-x \in S$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs.representations` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

R records the possible first generators in a two-step walk of displacement t.

**Definition 1.2 (Inverse-class support).**

$$P(t,x)=\operatorname{set}(x,-x,t-x,-(t-x))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs.pairSupport` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The set consists of the two generators and their negatives, with repetitions removed.

**Theorem 1.3 (Density lower bound).**

$$2|S| \le n+|R(S,t)|$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs.card_representations_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The intersection of S and its reflected translate has cardinality at least twice the size of S minus the group order.

**Theorem 1.4 (Disjoint support packing).**

$$t\neq 0\implies \exists M\subseteq R(S,t), (\forall x\in M, x\neq t-x\land x\neq -(t-x))\land (\forall x,y\in M, x\neq y\implies P(t,x)\operatorname{inter} P(t,y)=\emptyset)\land |R(S,t)|\le 8|M|+2$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs.exists_pair_packing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

At most two first generators solve twice x equals t in a finite cyclic group. A greedy packing of the other support sets loses at most eight first generators per selected pair. This is the cyclic-group input for the failure-mass bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs.card_representations_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs.exists_pair_packing`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs.pairSupport`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowPairs.representations`
