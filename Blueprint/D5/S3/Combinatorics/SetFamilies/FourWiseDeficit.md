# The two-point triple-deficit case

## Abstract

Strict degree bound for a covering four-wise union downset with triple deficit two.

The ground set is Fin n. A family consists of distinct subsets and degree counts its members containing a given point. Covering means every point belongs to at least one member. Downward closure means every subset of a member lies in the family. UnionDeficit(F,r,d) means that the union of any r members has at least d points missing, allowing repeated choices.

**Theorem 1.1 (Strict minimum degree bound).**

$$\forall n \in Nat,\; \forall F \in Family\left(n\right),\; (covering\left(F\right) \land downset\left(F\right) \land unionDeficit\left(F, 4, 1\right) \land unionDeficit\left(F, 3, 2\right) \land Not\left(unionDeficit\left(F, 3, 3\right)\right) \land unionDeficit\left(F, 2, 4\right)) \implies \exists x \in Fin\left(n\right),\; 32 \cdot degree\left(F, x\right) < 2^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamilies/FourWiseDeficit.strict_minimum_degree` (`✓ std3`). ∎

*Citation.* Peter Frankl and Jian Wang (2026). *The Minimum Degree of Four-wise Union Families*. URL: <https://arxiv.org/pdf/2612.09658v1>.

*Commentary.*

Choose a triple whose union misses two points. Downward closure lets us make its three members disjoint without changing their union. Together with those three members, any member containing both omitted points would cover the ground set. Thus the two links are families on the three blocks.

For each block the two trace families cannot produce a covering pair. The relative complements of the first trace family and the second trace family are disjoint. Their sizes add to at most the size of the block powerset. Each link injects into its trace tuples.

If both degrees reach the threshold, both trace injections are surjective and each complement count attains equality. The relative complement of every missing trace then lies in the other family. Extend a maximal trace by one point to produce a pair of traces missing exactly that point. Surjectivity combines the block witnesses into a pair of original members missing at most three points. This contradicts the two-member deficit of at least four.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamilies/FourWiseDeficit.strict_minimum_degree`
