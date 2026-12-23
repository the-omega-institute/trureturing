# Korsky’s Taylor-cancellation formula for shifted roots

## Abstract

The displayed Taylor-cancellation formula in Korsky’s Conjecture 5.1 fails for three cube roots.

**Definition 1.1 (The displayed formula in Conjecture 5.1).**

Lean statement: `D5/S0/Certificates/KorskyTaylorCancellationRefutation.claim`

*Formalization.* `D5/S0/Certificates/KorskyTaylorCancellationRefutation.claim` (`✓ std3`).

*Citation.* Samuel Korsky (2026). *Inhomogeneous Approximation by Sums of Roots*. URL: <https://arxiv.org/abs/2605.27233v1>.

*Commentary.*

Section 5, p. 8, says “For every d ≥ 2 and k ≥ 1,” and “for infinitely many integers M.” The claim fixes k positive integer weights, k integer shifts and perturbations, an integer-valued linear polynomial, a real λ ≠ 0 and a remainder bound after d and k are chosen. The coefficient of M raised to −(dk−1) is λ and the absolute error is bounded by a fixed constant times |M| raised to −dk. The slope and intercept are integers by evaluation at 1 and 0. M = 0 is excluded because the formula uses inverse powers. Each real radical solves the d-th power equation. For even d, both tails use the nonnegative principal root at integers with nonnegative radicands. For odd d the root is signed.

**Theorem 1.2 (The obstruction for three cube roots).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/KorskyTaylorCancellationRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/korsky-2026-taylor-cancellation-conjecture-5-1` (refuted) by `D5/S0/Certificates/KorskyTaylorCancellationRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"korsky-2026-taylor-cancellation-conjecture-5-1","declaration_gid":"D5/S0/Certificates/KorskyTaylorCancellationRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Samuel Korsky (2026). *Inhomogeneous Approximation by Sums of Roots*. URL: <https://arxiv.org/abs/2605.27233v1>.

*Commentary.*

At d = k = 3, compare an expansion through M raised to −5 with the displayed formula, whose proposed first correction is λ times M raised to −8. With Sⱼ = Σᵢ Aᵢvᵢuᵢʲ and Q = Σᵢ Aᵢvᵢ², the coefficients at orders 2 through 5 are S₀/3, −2S₁/3, S₂ and −4S₃/3 − Q/9. The monic product over the three shifts makes S₃ zero when the first three moments vanish, including repeated shifts. The fourth coefficient then forces Q = 0. Positive weights force every perturbation to vanish. The sum equals the matched affine term, so the error bound would force |λ| ≤ C/|M| along an unbounded tail. An infinite subset of the integers is unbounded above or below. On the positive tail the cube equation agrees with the positive-base real power. On the negative tail, X = −M sends each signed root to its negative and sends shifts and perturbations to their negatives. The reflected slope stays fixed, the intercept and λ change sign, and the absolute remainder bound is preserved.

On p. 10 the paper gives the finite coefficient form with positive rational weights and rational shifts and perturbations. At d = k = 3 its required range includes the four coefficients above, which already force every perturbation to vanish. The proof contains a conditional obstruction for 3 ≤ k ≤ d given the corresponding Taylor remainder bound for the actual roots. The bound used in the public refutation is established for d = k = 3.

On p. 8 the paper uses “Equivalently, after absorbing the weights” before asserting gₖ,ᵈ(N) ≪ N raised to −(k − 1/d) for every sufficiently large N, with a constant depending on d and k. Weight absorption rewrites A·x raised to 1/d as (Aᵈx) raised to 1/d for a positive radicand x and a positive weight A. This maps the shifted-power family into sums with positive radicands. The gap on p. 3 minimizes the distance to an integer over independently chosen positive radicands bounded by N, excluding integer sums. Its proposed cubic exponent 8/3 remains outside the refutation. The uniform-target exponent in Conjecture 1.2 on p. 3 also remains outside its scope.

## References

- Truth anchor: `D5/S0/Certificates/KorskyTaylorCancellationRefutation.claim`
- Truth anchor: `D5/S0/Certificates/KorskyTaylorCancellationRefutation.result`
