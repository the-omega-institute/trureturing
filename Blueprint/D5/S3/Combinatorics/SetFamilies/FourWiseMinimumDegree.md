# Minimum degree of four-wise union families

## Abstract

The sharp four-wise union minimum degree and its equality families.

Let the ground set have n points, with n positive. The union of any four family members, with repetitions allowed, omits a point. The degree of a point counts the members that contain it.

**Theorem 1.1 (Sharp bound).**

$$\forall n \in Nat,\; \forall F \in Family\left(n\right),\; (1 \le n \land unionDeficit\left(F, 4, 1\right)) \implies (\exists x \in Fin\left(n\right),\; 32 \cdot degree\left(F, x\right) \le 2^{n})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamilies/FourWiseMinimumDegree.four_wise_minimum_degree` (`✓ std3`). ∎

*Citation.* Peter Frankl and Jian Wang (2026). *The Minimum Degree of Four-wise Union Families*. URL: <https://arxiv.org/pdf/2612.09658v1>.

*Commentary.*

The downward closure preserves the union condition and can only increase degrees. If the minimum degree reaches the threshold, the closure covers the ground set. The strict triple-deficit bounds exclude both strict cases and force a three-point hole.

**Theorem 1.2 (All equality families).**

$$\forall n \in Nat,\; \forall F \in Family\left(n\right),\; (1 \le n \land unionDeficit\left(F, 4, 1\right)) \implies ((\forall x \in Fin\left(n\right),\; 2^{n} \le 32 \cdot degree\left(F, x\right)) \iff (\exists Z \in SubsetOfFin\left(n\right),\; \lvert Z \rvert = 5 \land F \subseteq braceDaykin\left(Z\right) \land (\forall A \in SubsetOfFin\left(n\right),\; \lvert intersect\left(A, Z\right) \rvert = 1 \implies A \in F)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamilies/FourWiseMinimumDegree.four_wise_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Frankl and Jian Wang (2026). *The Minimum Degree of Four-wise Union Families*. URL: <https://arxiv.org/pdf/2612.09658v1>.

*Commentary.*

In the hole case the downward closure is the Brace–Daykin family on five fixed points. Each of those points must retain its full link in the original family. This forces every member meeting the five-point set exactly once to be present.

Members disjoint from the five points can be chosen freely. The forced members give each fixed point degree 2^(n-5). A point outside the block lies in five disjoint such links and has at least that degree.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamilies/FourWiseMinimumDegree.four_wise_equality`
- Truth anchor: `D5/S3/Combinatorics/SetFamilies/FourWiseMinimumDegree.four_wise_minimum_degree`
- Dependency: [D5/S3/Combinatorics/SetFamilies/FourWiseHole](FourWiseHole.md)
- Dependency: [D5/S3/Combinatorics/SetFamilies/FourWiseLargeTripleDeficit](FourWiseLargeTripleDeficit.md)
