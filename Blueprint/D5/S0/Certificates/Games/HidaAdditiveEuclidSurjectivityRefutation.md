# Hida's additive Euclid digit sequences

## Abstract

The constant one sequence cannot occur as the infinite digit sequence of Hida's additive Euclid game.

The ordinary Gauss step recovers its digit by taking a floor, as in `D5/S1/Depth/ContinuedFractions/GaussInverseStep.gauss_inverse_step_recovers_quotient`. Hida's grouped move uses a ceiling allowance and requires each new remainder to stay positive for play to continue indefinitely.

**Definition 1.1 (Realizing a digit sequence).**

$$\forall a \in \mathbb{N} \to \mathbb{N},\; \forall x \in \mathbb{N} \to \mathbb{R},\; Realizes\left(a, x\right) \Leftrightarrow ((0 < x\left(1\right)) \land ((x\left(1\right) \le x\left(0\right)) \land ((x\left(0\right) < 1) \land (\forall i \in \mathbb{N},\; (0 < x\left(i + 2\right)) \land ((x\left(i + 2\right) < x\left(i + 1\right)) \land ((x\left(i + 2\right) = x\left(i\right) + (a\left(i\right):\mathbb{R}) \cdot x\left(i + 1\right) - 1) \land (\operatorname{Int}.\operatorname{ceil}\left(\frac{1 - x\left(i\right)}{x\left(i + 1\right)}\right) = (a\left(i\right):\mathbb{Z}))))))))$$

*Formalization.* `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes` (`✓ std3`).

*Citation.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

Index zero here corresponds to index one in the paper. The initial coordinates may be equal. At each move the player uses a positive integer part of the remaining allowance. When the allowance reaches zero, the coordinates switch. The grouped step leaves a remainder smaller than the preceding second coordinate. A zero remainder ends play, so an infinite orbit requires every remainder to be positive. The recurrence uses the digit as a real number and the ceiling gives the same digit as an integer.

**Definition 1.2 (The proposed surjectivity).**

$$claim = (\forall a \in \mathbb{N} \to \mathbb{N},\; (\forall i \in \mathbb{N},\; 0 < a\left(i\right)) \Rightarrow ((\forall i \in \mathbb{N},\; \forall j \in \mathbb{N},\; (i \le j) \Rightarrow (a\left(i\right) \le a\left(j\right))) \Rightarrow (\exists x \in \mathbb{N} \to \mathbb{R},\; Realizes\left(a, x\right))))$$

*Formalization.* `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.claim` (`✓ std3`).

*Citation.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

Section 4, p. 19 asks whether every weakly increasing infinite sequence of positive integers is the code of a position outside E. The existential witness is an orbit satisfying Realizes.

**Theorem 1.3 (The constant one code is impossible).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/hida-2026-additive-euclid-surjectivity` (refuted) by `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hida-2026-additive-euclid-surjectivity","declaration_gid":"D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

The constant one sequence is positive and weakly increasing. Suppose it has a realizing orbit. The initial order and the strict decreases bound every coordinate above by the first. With digit one, the recurrence subtracts one minus the current first coordinate from the current second coordinate. Each drop is therefore at least one minus the initial first coordinate, a fixed positive amount. After n steps the remainder is at most the initial second coordinate minus n times that amount. Choose n larger than the initial second coordinate divided by the fixed drop. The bound is then negative, contradicting positivity.

## References

- Truth anchor: `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes`
- Truth anchor: `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.claim`
- Truth anchor: `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.result`
- Truth anchor: `D5/S1/Depth/ContinuedFractions/GaussInverseStep.gauss_inverse_step_recovers_quotient`
