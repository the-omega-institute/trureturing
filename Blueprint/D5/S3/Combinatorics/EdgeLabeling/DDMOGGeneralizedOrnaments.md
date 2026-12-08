# Generalized DDMOG ornaments

## Abstract

Exact internal arc minima and the sharp base order for four high vertices.

**Theorem 1.1 (Exact internal arc counts and four-high base order).**

$$\forall s,k: Nat, 0 < s \to (((k < 4) \to \operatorname{Counts}\left(s, k\right) = \emptyset) \land (s = 1 \to 4 \le k \to \operatorname{IsLeast}\left(\operatorname{Counts}\left(s, k\right), 4\right)) \land (s = 2 \to k = 4 \to \operatorname{IsLeast}\left(\operatorname{Counts}\left(s, k\right), 3\right)) \land (s = 2 \to 5 \le k \to \operatorname{IsLeast}\left(\operatorname{Counts}\left(s, k\right), 2\right)) \land (3 \le s \to 4 \le k \to \operatorname{IsLeast}\left(\operatorname{Counts}\left(s, k\right), 0\right)) \land (3 \le s \to k = 4 \to (\operatorname{IsLeast}\left(\operatorname{ZeroBaseOrders}\left(s, k\right), \operatorname{R}\left(s\right)\right) \land \operatorname{R}\left(s\right) \in \operatorname{EdgelessZeroBaseOrders}\left(s, k\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments.counts_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

This is the internal-arc question of Question 1.11 in the generalized attachment model of Definition 4.1 and equation (7), in Aceska, Lort, Ripperger and Wilcher, arXiv:2611.10196v1. The weighted sum of Definitions 1.4 and 1.5 has its own attachment rule.

The base has a specified consecutive DDM labeling. The oriented join retains both internal arc relations and permits cross arcs in either direction. Consecutive labeling leaves the ornament the upper block of labels. The parameter s counts base vertices incident to a cross arc. Internal arcs are counted in the ornament digraph.

Counts(s,k) is the set of feasible internal arc counts over bases of unrestricted order. For positive s and k below four it is empty. For k at least four, its minimum is 4 for s = 1, 3 for s = 2 and k = 4, 2 for s = 2 and k at least five, and 0 for s at least three.

Let ZeroBaseOrders(s,k) be the set of base orders that admit zero internal ornament arcs, and EdgelessZeroBaseOrders(s,k) its counterpart restricted to edgeless bases. For at least three sites and four high vertices, the least unrestricted base order R(s) is s in residues 0 and 3 modulo 4 and s + 1 in residues 1 and 2. An edgeless base attains it.

Both the base and joined weights are zero, so the two sums of high labels at each attachment site agree. An active row has at least three neighbors. At base order n greater than zero, the first two high labels sum to 2n + 3, strictly larger than the third label n + 3. Orders below four are therefore infeasible.

With one site, each nonisolated internal vertex has at least two internal neighbors, since every nonisolated joined vertex has at least three neighbors. At most three internal arcs would force a triangle on the three high vertices incident to the site. At each vertex the difference between the other two high labels would have magnitude equal to the site label. Three distinct real numbers cannot have all pairwise differences of equal magnitude.

With two sites, each high vertex adjacent to a site has positive internal degree. At least three such vertices force two internal arcs. For four high labels, each nonzero balanced cross row has signs (+,-,-,+) or their negatives. Thus all four vertices have the same absolute cross contribution. Two internal arcs would form a matching on four vertices, where the absolute internal weight at each endpoint is its partner's distinct label. Hence three arcs are required.

Every base has at least as many vertices as there are sites. With equality, every row is active, so the first high column has a sign of plus or minus one at each base vertex. Zero internal arcs force its signed sum of base labels to vanish. Modulo two, either sign contributes the base label itself, so the total s(s + 1)/2 must be even. That total is odd for residues 1 and 2 modulo 4, which excludes base order s in those residues.

For one site take the directed cycle 3 to 4 to 5 to 6 to 3. Base label 2 receives from 3 and 6 and sends to 4 and 5. For two sites and four highs use arcs 4 to 3, 5 to 3, and 3 to 6. Base labels 1 and 2 each receive from 3 and 6 and send to 4 and 5. For two sites and at least five highs use arcs 4 to 3 and 3 to 7. Each site receives from 7 and sends to 3 and 4. All base graphs in these witnesses are edgeless. Additional high labels are isolated.

For s at least three, start with equal-sum partitions 1 + 2 = 3, 1 + 4 = 2 + 3, 1 + 3 + 4 = 2 + 6, and 4 + 7 = 1 + 2 + 3 + 5 for three, four, five, and six sites respectively. An unused base label has sign zero. Append consecutive blocks of four base labels with signs (+,-,-,+), whose signed sum is zero. Give the four high labels signs (+,-,-,+). The products specify cross directions, so each weight factors through one of two vanishing signed sums. Both internal graphs are edgeless. For four highs this reaches base order R(s). Isolated high vertices extend the zero arc witness to larger ornament orders.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments.counts_classification`
