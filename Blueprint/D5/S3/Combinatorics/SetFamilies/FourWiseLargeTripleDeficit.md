# The triple-deficit-three case

## Abstract

A strict minimum-degree bound for covering four-wise union families with triple deficit at least three.

The degree of a point counts family members that contain it. Every point occurs, the union of any four members omits a point, and the union of any three members omits at least three points. Both union conditions allow repeated members.

**Theorem 1.1 (The degree bounds).**

$$\forall n \in Nat,\; \forall F \in Family\left(n\right),\; (1 \le n \land covering\left(F\right) \land unionDeficit\left(F, 4, 1\right) \land unionDeficit\left(F, 3, 3\right)) \implies (\exists x \in Fin\left(n\right),\; degree\left(F, x\right) \le \frac{7}{4} \cdot (1 - \sqrt{\frac{7}{32}}) \cdot \frac{2^{n}}{32} \land degree\left(F, x\right) < \frac{932}{1000} \cdot \frac{2^{n}}{32})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamilies/FourWiseLargeTripleDeficit.minimum_degree_of_large_triple_deficit` (`✓ std3`). ∎

*Citation.* Peter Frankl and Jian Wang (2026). *The Minimum Degree of Four-wise Union Families*. URL: <https://arxiv.org/pdf/2612.09658v1>.

*Commentary.*

The downward closure enlarges degrees and preserves both union conditions. The density estimate for covering families is 7/64. The proof compresses the family and proves this estimate together with a 1/16 estimate for shifted families whose triples omit at least four points.

The quartic Walsh moment bounds the least degree in the downward closure. The scalar bound increases up to density 7/64 and gives the square-root expression. A rational lower bound on the square root gives the strict decimal estimate in the same conclusion.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamilies/FourWiseLargeTripleDeficit.minimum_degree_of_large_triple_deficit`
