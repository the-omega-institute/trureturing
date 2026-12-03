# Bounds for the two indices of a bipartite graph

## Abstract

Bipartite sign change and an odd-center fold bound the two graph indices.

**Theorem 1.1 (At most two sums for each difference).**

$$\operatorname{Bipartite}(G) \implies  \operatorname{sum}(G) \leq  2\times \operatorname{dif}(G)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities.sumIndex_le_twice_diffIndex` (`✓ std3`). ∎

*Citation.* Joshua Harrington; Eugene Henninger-Voss; Kedar Karhadkar; Emily Robinson; Tony W. H. Wong (2022). *Sum Index and Difference Index of Graphs*. DOI: [10.1016/j.dam.2022.10.020](https://doi.org/10.1016/j.dam.2022.10.020). URL: <https://arxiv.org/abs/2008.09265v2>.

*Commentary.*

Translate a difference-minimizing labeling into the positive integers and negate the labels on one part. Each sum in the new injection is one of the two signed versions of an old absolute difference. This is the bound in Harrington et al., Theorem 3.3.

**Theorem 1.2 (At least two sums permit one collision).**

$$(\operatorname{Bipartite}(G) \land  2\leq \operatorname{sum}(G)) \implies  \operatorname{dif}(G) \leq  \operatorname{sum}(G)-1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities.diffIndex_le_sumIndex_sub_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Shift the sums by a chosen sum and divide by their positive gcd. The normalized set contains zero and an odd element t. Reflected labels have quotients relative to a representative in each component. Double the quotients and add t on one side to separate the parts by parity. Translate the components to obtain a global injection. Its absolute differences are the folded values |2z−t|, with zero and t giving the same value.

**Theorem 1.3 (A sum index of one forces a difference index of one).**

$$\operatorname{sum}(G)=1 \implies  \operatorname{dif}(G)=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities.diffIndex_eq_one_of_sumIndex_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A sum-minimizing labeling gives at most one neighbor at each vertex. The graph is a nonempty matching together with isolated vertices. Label edge endpoints by disjoint consecutive pairs of integers.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities.diffIndex_eq_one_of_sumIndex_eq_one`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities.diffIndex_le_sumIndex_sub_one`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities.sumIndex_le_twice_diffIndex`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/HaslegraveIndexCore](HaslegraveIndexCore.md)
