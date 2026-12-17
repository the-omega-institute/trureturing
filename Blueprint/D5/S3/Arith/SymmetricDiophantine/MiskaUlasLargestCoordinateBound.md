# The largest-coordinate bound of Miska–Ulas Conjecture 4.8

## Abstract

The Miska–Ulas quartic bounds the largest coordinate of every positive, nondecreasing integer tuple of length n ≥ 4 that satisfies σ₃ = σₙ.

**Theorem 1.1 (The largest coordinate is at most the proposed quartic).**

$$\forall n: \mathbb{N}, (4 \le n) \Rightarrow (\forall X: \operatorname{Fin}\left(n\right) \to \mathbb{N}, (\forall i: \operatorname{Fin}\left(n\right), 0 < X\left(i\right)) \Rightarrow ((\operatorname{Monotone}\left(X\right)) \Rightarrow (\forall m: \mathbb{N}, (m = \operatorname{MvPolynomial.eval}\left(X, \operatorname{MvPolynomial.esymm}\left(\operatorname{Fin}\left(n\right), \mathbb{N}, 3\right)\right)) \Rightarrow ((m = \operatorname{MvPolynomial.eval}\left(X, \operatorname{MvPolynomial.esymm}\left(\operatorname{Fin}\left(n\right), \mathbb{N}, n\right)\right)) \Rightarrow ((X\left(\langle n - 1\rangle\right): \mathbb{Q}) \le \frac{1}{12} \cdot (27 \cdot (n: \mathbb{Q})^{4} - 190 \cdot (n: \mathbb{Q})^{3} + 471 \cdot (n: \mathbb{Q})^{2} - 500 \cdot (n: \mathbb{Q}) + 216))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound.largest_coordinate_le` (`✓ std3`). ∎

*Resolves.* `Problems/miska-ulas-2022-conjecture-4-8-largest-coordinate` (proved) by `D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound.largest_coordinate_le`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"miska-ulas-2022-conjecture-4-8-largest-coordinate","declaration_gid":"D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound.largest_coordinate_le","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Piotr Miska; Maciej Ulas (2022). *On the Diophantine equation σ₂(X̄ₙ) = σₙ(X̄ₙ)*. DOI: [10.1142/S1793042124500635](https://doi.org/10.1142/S1793042124500635). URL: <https://arxiv.org/abs/2203.03942v1>.

*Commentary.*

The conclusion is the second inequality on p. 16 of arXiv:2203.03942v1. The tuple uses zero-based Fin n indices, so the last index has value n − 1. The entries are positive and nondecreasing. The two equalities identify the same natural number m with the evaluations of the third and nth elementary symmetric polynomials. The bound is evaluated over ℚ.

Write the last two entries as c ≤ d and let Z be the preceding multiset of length N = n − 2. Set A = ∏Z − σ₁(Z), B = σ₂(Z), and C = σ₃(Z). The equation gives Acd = B(c + d) + C and Ac − B ≥ 1. For N ≥ 32, shifted elementary symmetric sums bound d when A ≤ N². For A > N², estimates based on the maximum prefix entry bound B/(A max Z) away from one at each order and control d.

For 4 ≤ n ≤ 33, a certificate checks nondecreasing prefixes. The ratio σ₃/σₙ is nonincreasing in each positive coordinate, so the least admissible completion supplies a pruning bound. At the final two entries, (Ac − B)(Ad − B) = B² + AC gives the exact divisibility check. Lean verifies every finite-order certificate using decidability.

The separate degree-six bound on m has a counterexample at n = 11. The counterexample family attains the quartic for every n ≥ 4.

## References

- Truth anchor: `D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargestCoordinateBound.largest_coordinate_le`
- Dependency: [D5/S3/Combinatorics/Graph/MultipartiteCHS/Extremal](../../Combinatorics/Graph/MultipartiteCHS/Extremal.md)
- Narrative reference: [D5/S3/Arith/MiskaUlasSigmaThreeBound](../MiskaUlasSigmaThreeBound.md)
