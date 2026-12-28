# Injectivity of Hida's infinite additive Euclid code

## Abstract

Two distinct real positions yield the same infinite additive Euclid code of successive powers of four.

**Definition 1.1 (The proposed injectivity).**

$$claim = (\forall a \in \mathbb{N} \to \mathbb{N},\; (\forall i \in \mathbb{N},\; 0 < a\left(i\right)) \Rightarrow ((\forall i \in \mathbb{N},\; \forall j \in \mathbb{N},\; (i \le j) \Rightarrow (a\left(i\right) \le a\left(j\right))) \Rightarrow (\forall x \in \mathbb{N} \to \mathbb{R},\; \forall y \in \mathbb{N} \to \mathbb{R},\; (Realizes\left(a, x\right)) \Rightarrow ((Realizes\left(a, y\right)) \Rightarrow ((x\left(0\right), x\left(1\right)) = (y\left(0\right), y\left(1\right)))))))$$

*Formalization.* `D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.claim` (`✓ std3`).

*Citation.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

Section 4, p. 19 asks, “Is this correspondence one-to-one?” The claim expresses injectivity on positions outside E, using indices that start at zero. The two initial coordinates may be equal within each pair. The proposed conclusion is equality of the ordered initial pairs. Both orbits satisfy `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes` for the same code.

The proof of Hida's Theorem 3 groups legal moves into transitions. Every play reaches the next pair after finitely many moves. A positive strictly smaller remainder at each step gives an infinite orbit. The recurrence casts each digit to a real number. The integer ceiling is compared with the digit cast to an integer.

**Theorem 1.2 (Distinct positions with the same code).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/hida-2026-additive-euclid-injectivity` (refuted) by `D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hida-2026-additive-euclid-injectivity","declaration_gid":"D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

Take the digit at index i to be four to the power i plus one (with i plus one as the exponent). Fix a first coordinate b between three eighths and one half. On sequences valued in the closed interval from zero to one half, set coordinate zero to b and set coordinate i plus one to one minus the old coordinate i plus the old coordinate i plus two, all divided by the digit at i. This is a self-map of the complete space with the uniform distance, and its contraction constant is at most one half.

At a fixed point, the digit times the next coordinate lies between one half and three halves. Successive digits grow by a factor of four, so each remainder is positive and strictly smaller than its predecessor. The first step has second coordinate at most three eighths. Rearranging the affine recurrence and using the strict bounds recovers the prescribed ceiling at every index. Choosing b equal to three eighths and one half gives distinct first coordinates and hence distinct pairs.

## References

- Truth anchor: `D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.claim`
- Truth anchor: `D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation.result`
- Truth anchor: `D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes`
- Dependency: [D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation](HidaAdditiveEuclidSurjectivityRefutation.md)
