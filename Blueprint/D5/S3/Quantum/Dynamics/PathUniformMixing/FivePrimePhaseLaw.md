# Finite stretched phase law for intersecting rows and columns

## Abstract

For each natural number b ≥ 6, set m = 5b+2 and λ = stretch(m) = 2(mF₀(m)−F₁(m))/((m−1)Z(m)), where Z(m) = F₀(m)+576(m−2)(m−7) and F₀ and F₁ are the ambient density and energy-weighted density means.

**Theorem 1.1 (Exact finite stretched moments).**

$$6 \leq b \Rightarrow (\frac{36}{31} < stretch\left(m\right) \land \exists k, w, z, ((\forall a \in A, 0 \leq w\left(a\right)) \land \sum_{a \in A} w\left(a\right) = 1 \land (\forall a \in A, (\forall i \in I, \left|z\left(a, i\right)\right| = 1)) \land (\forall a \in A, (\forall i \in I, z\left(a, i\right)^{11} = 1)) \land (\forall a \in A, (\forall r \in B, \prod_{i \in R\left(r\right)} z\left(a, i\right) = 1)) \land (\forall a \in A, (\forall c \in C, \prod_{i \in K\left(c\right)} z\left(a, i\right) = 1)) \land (\forall i, j \in I, i \neq j \Rightarrow \sum_{a \in A} w\left(a\right) z\left(a, i\right) \overline{z\left(a, j\right)} = -\frac{stretch\left(m\right)}{2 m}) \land (\forall i, j \in I, \sum_{a \in A} w\left(a\right) z\left(a, i\right) z\left(a, j\right) = 0)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseLaw.finite_five_prime_stretched_phase_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set I has m slots. The labels B and C index the rows R(r) and columns K(c), and A = Fin(k) labels the atoms. The weights w are real and the phases z are complex eleventh roots of unity. The five positions of each row and the 2b+1 positions of each column have product one. Positive and negative powers in the energy expansion are indexed by ordered words of equal length.

A nonzero lattice term in a difference readout at degree at most four uses both marked positions in distinct rows and occurs at degree four. Its two words each enumerate the four remaining positions of one row, giving (4!)² = 576. For a sum readout the exponent has augmentation two, including when the two marked positions coincide.

The correcting density sums 576 times the squared phase difference over unordered pairs of slots in distinct rows. Its equal ordered-pair expression uses 576(1−zᵢ conj(zⱼ)) per oriented pair. Its expectation is C and its difference readout cancels the extra 576 by orthogonality of short characters.

On the full torus, relabelling the root draws and averaging over labelled permutations gives each distinct conjugate readout the value (F₁−mF₀)/(m(m−1)). Dividing the corrected density by its positive total yields the claimed weights and the normalized moment −λ/(2m).

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseLaw.finite_five_prime_stretched_phase_law`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseMoments](FivePrimePhaseMoments.md)
