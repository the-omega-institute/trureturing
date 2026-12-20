# One-dimensional success flags for heralded trine cloning

## Abstract

Sharp mean success and optimizer classification for one-dimensional trine cloning flags.

Let S = {0, 1, 2} and let ω be a primitive cube root of unity. The matrices A and B are the Grams of the two-copy and three-copy families built from ψⱼ = (1, ωʲ)/√2. Write R(p,H) = A − p(B ∘ H), where ∘ is entrywise multiplication. With the book's conjugate-linear-first convention, z is the outer-Gram factor, the conjugate of the scaled success-flag coordinates in a unit basis of the flag line. Thus H = zz∗ and Hⱼⱼ = |zⱼ|² is the success probability for label j. Feasibility requires R(1,H) to be positive semidefinite.

Put D = diag(ωʲ), x = √(3/2)Dz, aⱼ = |xⱼ|², L = Σⱼ aⱼ, t₀ = 169/121 and L₀ = 2 + t₀. The copy Gram formulas give the unitarily conjugated and scaled residual K = 12 D R(1,zz∗) D∗ = 9 diag(1 − aⱼ) + 3J + xx∗, where J is the all-ones matrix. The mean success probability under equal priors is Re tr(H)/3 = 2L/9.

**Theorem 1.1 (Sharp mean bound for a one-dimensional flag).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow (\forall (z: \mathbb{C}^{3}), (\operatorname{PSD}\left(R\left(1, zz^{*}\right)\right)) \Rightarrow (\frac{\operatorname{Re} \operatorname{tr}(zz^{*})}{3} \le \frac{274}{363}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineSingleFlagMean.one_dimensional_mean_success_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct i, j and k let t = aᵢ and d = |xⱼ − xₖ|². Compress K to the columns eᵢ and eⱼ − eₖ. Its diagonal entries are 12 − 8t and 9(2 − aⱼ − aₖ) + d, and the off-diagonal entry has squared modulus td. The determinant is nonnegative, giving (12 − 9t)d ≥ 9(12 − 8t)(L − 2 − t). Equivalently, (12 − 9t)[d − 8(L − 2 − t) − 4/3] ≥ 12(L − 10/3).

If every aᵢ ≤ 4/3 and L ≥ L₀, all three brackets are positive. Their sum is Σd − 16L + 44, where Σd = 3L − |Σⱼ xⱼ|². Thus L < 44/13 < L₀, a contradiction. If every aᵢ < t₀ and some t > 4/3, then 12 − 8t is positive and the first compression inequality gives L ≤ 2 + t < L₀.

For any i with t = aᵢ ≥ t₀, test K on 5eⱼ − 11eᵢ for each j ≠ i. The quadratic form is 135(1 − aⱼ) − (11979/13)(t − t₀) − 65|xⱼ + (11/13)xᵢ|². Summing the two nonnegative forms gives 135(L₀ − L) ≥ (23958/13 − 135)(t − t₀) + 65 Σⱼ≠ᵢ |xⱼ + (11/13)xᵢ|². The right side is nonnegative. The resulting bound 2L₀/9 = 274/363 lies strictly between the uniform one-dimensional optimum 2/3 and the unrestricted mean optimum 4/5.

**Theorem 1.2 (Equality at one-dimensional mean success 274/363).**

$$\forall (\omega: \mathbb{C}), ((\omega^{3} = 1) \land (\omega \ne 1)) \Rightarrow (\forall (z: \mathbb{C}^{3}), ((\operatorname{PSD}\left(R\left(1, zz^{*}\right)\right)) \land (\frac{\operatorname{Re} \operatorname{tr}(zz^{*})}{3} = \frac{274}{363})) \Leftrightarrow (\exists (i: S), \exists (u: \mathbb{C}), (\left|u\right| = 1) \land ((\sqrt{\frac{3}{2}} \cdot \omega^{i} \cdot z_{i} = -\frac{13}{11} \cdot u) \land (\forall (j: S), (j \ne i) \Rightarrow (\sqrt{\frac{3}{2}} \cdot \omega^{j} \cdot z_{j} = u)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineSingleFlagMean.one_dimensional_mean_success_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality forces aᵢ = t₀ and both squared moduli to vanish. The other two amplitudes are the common unit phase u = −(11/13)xᵢ, while xᵢ = −(13/11)u. For x = (1, 1, −13/11), direct substitution gives K = ww∗ with w = (2, 2, 10/11), and L = L₀. A permutation conjugates K by the same permutation of coordinates, and a common unit phase leaves K invariant. Conjugating back by D∗ and dividing by 12 gives a positive semidefinite failure Gram for every listed vector. Taking zⱼ = √(2/3)ω⁻ʲxⱼ realizes each choice of the exceptional index and unit phase, so 274/363 is attained.

## References

- Truth anchor: `D5/S3/Quantum/PureState/TrineSingleFlagMean.one_dimensional_mean_success_bound`
- Truth anchor: `D5/S3/Quantum/PureState/TrineSingleFlagMean.one_dimensional_mean_success_eq_iff`
- Dependency: [D5/S3/Quantum/PureState/TrineHeraldedCloning](TrineHeraldedCloning.md)
