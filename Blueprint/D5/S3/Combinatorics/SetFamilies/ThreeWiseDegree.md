# The three-wise union degree bound

## Abstract

A minimum-degree bound for three-wise union families on nonempty ground sets.

The degree of a point counts the members of the family that contain it. The union of any three members, allowing repetitions, must omit some point.

**Theorem 1.1 (Minimum degree).**

$$\forall n \in Nat,\; \forall F \in Family\left(n\right),\; (1 \le n \land unionDeficit\left(F, 3, 1\right)) \implies (\exists x \in Fin\left(n\right),\; 736 \cdot degree\left(F, x\right) \le 63 \cdot 2^{n})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamilies/ThreeWiseDegree.three_wise_minimum_degree` (`✓ std3`). ∎

*Citation.* Peter Frankl and Jian Wang (2026). *The Minimum Degree of Four-wise Union Families*. URL: <https://arxiv.org/pdf/2612.09658v1>.

*Commentary.*

If the family omits a point, its degree is zero. Otherwise take the downward closure and apply the size bound for three-wise union downsets. A four-point hole yields a point of degree at most 2^(n-4).

In the remaining case the family has density at most 9/32. The cubic Walsh moment and Parseval's identity yield the 63/736 bound. The point has at most that degree in the original family.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamilies/ThreeWiseDegree.three_wise_minimum_degree`
