# The three-point hole case

## Abstract

The minimum degree and equality case for a four-wise union downset with a three-point hole.

Each family consists of distinct subsets of Fin n. Covering means every point occurs. A downset contains every subset of each member. The cross-deficit condition for four members requires their union to miss at least one point. A three-point hole meets each member in at most one point. The minimum degree is the least of the point degrees.

**Theorem 1.1 (Sharp degree bound).**

$$\forall n \in Nat,\; \forall F \in Family\left(n\right),\; (covering\left(F\right) \land downset\left(F\right) \land unionDeficit\left(F, 4, 1\right) \land hasThreePointHole\left(F\right)) \implies (\exists x \in Fin\left(n\right),\; 32 \cdot degree\left(F, x\right) \le 2^{n}) \land ((\exists x \in Fin\left(n\right),\; 32 \cdot degree\left(F, x\right) = 2^{n}) \land (\forall x \in Fin\left(n\right),\; 2^{n} \le 32 \cdot degree\left(F, x\right)) \iff \exists Z \in SubsetOfFin\left(n\right),\; \lvert Z \rvert = 5 \land F = braceDaykin\left(Z\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamilies/FourWiseHole.minimum_degree_of_three_point_hole` (`✓ std3`). ∎

*Citation.* Peter Frankl and Jian Wang (2026). *The Minimum Degree of Four-wise Union Families*. URL: <https://arxiv.org/pdf/2612.09658v1>.

*Commentary.*

Take the three links indexed by the hole points and regard them as families on the complement of the hole. Their transversal unions miss at least two points. A single missing point gives a singleton that completes a union of four members covering the ground set. If no point is missing, repeat one of the three members to obtain such a union.

The cross two-union product bound gives a link of size at most 2^(n-5). At equality all three links are the same powerset of the complement of two further points. The four-wise union condition and the degree threshold force the links through those two points to be the same powerset.

The Brace–Daykin family consists of all subsets meeting the five fixed points at most once. Each of those five points has degree 2^(n-5). Every other point belongs to at least that many members.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamilies/FourWiseHole.minimum_degree_of_three_point_hole`
- Dependency: [D5/S3/Combinatorics/SetFamilies/CrossTwoUnionProduct](CrossTwoUnionProduct.md)
- Dependency: [D5/S3/Combinatorics/SetFamilies/FourWiseDeficit](FourWiseDeficit.md)
