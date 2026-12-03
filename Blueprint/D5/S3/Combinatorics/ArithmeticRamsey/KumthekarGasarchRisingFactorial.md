# The quadratic rising-factorial Rado number

## Abstract

The exact two-color Rado number of the quadratic rising factorial is twenty-one.

**Theorem 1.1 (The least forcing interval).**

$$\mathrm{forced}\left(n\right)\equiv(\forall color \in \mathbb{N} \to Bool,\; \exists x \in \mathbb{N},\; \exists y \in \mathbb{N},\; \exists z \in \mathbb{N},\; 1 \le x \le n \land \left(1 \le y \le n \land \left(1 \le z \le n \land \left(x - y = z \cdot (z + 1) \land \mathrm{color}\left(x\right) = \mathrm{color}\left(y\right) = \mathrm{color}\left(z\right)\right)\right)\right))\quad\mathrm{forced}\left(21\right) \land (\forall n \in \mathbb{N},\; 0 < n \Rightarrow \left(n < 21 \Rightarrow \left(\neg \mathrm{forced}\left(n\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ArithmeticRamsey/KumthekarGasarchRisingFactorial.risingFactorialRadoNumber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ishan Kumthekar, William Gasarch (2026). *Exact Rado Numbers for Polynomial Difference Equations*. DOI: [10.48550/arXiv.2611.40205](https://doi.org/10.48550/arXiv.2611.40205). URL: <https://arxiv.org/abs/2611.40205v1>.

*Commentary.*

The local predicate forced(n) quantifies over Boolean colorings of the natural numbers and uses only their restrictions to the positive interval of length n. Every coloring of that interval extends to the natural numbers. Variables may repeat.

On the interval of length twenty, color 1, 2, 5, 6, 15, 16, 19 and 20 red. The red pairs have neither gap two nor gap six, and the blue pairs have no gap twelve. These are the only possible positive gaps in the equation on this interval.

On the interval of length twenty-one, an avoiding coloring would give 3 and 17 the color opposite to 1 and give 15 the color of 1, using the triples (3,1,1), (15,3,3) and (17,15,1). The triples (9,3,2) and (15,9,2) force 9 and 2 to differ. If 9 has the color of 1, (11,9,1) forces (17,11,2) to be monochromatic. If 9 has the color of 3, (21,9,3) forces (21,15,2) to be monochromatic.

This gives the value at k = 2 and c = 1, the parameter pair excluded in Section 5.6 of Kumthekar and Gasarch.

## References

- Truth anchor: `D5/S3/Combinatorics/ArithmeticRamsey/KumthekarGasarchRisingFactorial.risingFactorialRadoNumber`
