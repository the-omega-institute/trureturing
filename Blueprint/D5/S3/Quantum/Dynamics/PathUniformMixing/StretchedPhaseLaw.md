# Stretched phase moments at odd squares

## Abstract

A finite law on the block product-one subgroup has an exact stretched negative conjugate moment.

Take an odd integer p > 1, put q = p², b = floor(p/2), and set λ = 1 + 1/(2p). Take I = {1, …, floor(q/2)} and let B(r) consist of the indices whose residues modulo p are r or −r. There are b blocks of size p and b singleton coordinates.

**Theorem 1.1 (Strict finite phase law at odd squares).**

$$1 < \lambda \land \exists k, w, z, {(\forall a \in A, 0 \leq w\left(a\right)) \land \sum_{a \in A} w\left(a\right) = 1 \land (\forall a \in A, (\forall i \in I, \left|z\left(a, i\right)\right| = 1)) \land (\forall a \in A, \forall r, 1 \leq r \leq b \Rightarrow \prod_{i \in B\left(r\right)} z\left(a, i\right) = 1) \land (\forall i, j \in I, i \neq j \Rightarrow \sum_{a \in A} w\left(a\right) \cdot z\left(a, i\right) \cdot \overline{z\left(a, j\right)} = -\frac{\lambda}{p^{2} - 1}) \land (\forall i, j \in I, \sum_{a \in A} w\left(a\right) \cdot z\left(a, i\right) \cdot z\left(a, j\right) = 0)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw.finite_square_stretched_phase_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here k is a natural number, A = Fin(k) indexes the atoms, w(a) is real, and z(a,i) is complex. In the correlated grouped law, choose a word of b roots and independently permute it on the blocks and the singletons, multiplying the singleton copy by −1. For b > 1, mix the all-one word and the word with exponents 0, 2, …, 2b − 2 so the expected squared norm of the sum is b²/(2b − 1). The geometric sum gives norm at most one for the spaced word with ζ = exp(2πi/p), while the all-one word has squared norm b².

For a word with sum S, a distinct pair on the same side has conjugate moment (|S|² − b)/(b(b − 1)), and a pair across the two sides has conjugate moment −|S|²/b² by independence. At the target squared norm both formulas give −1/(p − 2). For p = 3 the two groups have opposite unit phases, giving moment −1 directly.

Mix the correlated grouped law with independent uniform group roots, with conditional probability α = λp(p − 2)/((p − 1)(p + 1 − λ)) for the correlated law. Take the entire grouped branch with probability x = (1 − λ/(p + 1))/p, and use the independent full-root permutation branch with probability 1 − x. The probabilities α and x lie strictly between zero and one. The within-block moment is x − (1 − x)/(p − 1) and the distinct-group moment is −xα/(p − 2). Both are −λ/(p² − 1).

The constant roots on the blocks and the full-root permutations both have block product one. All coordinates have unit modulus, including the signed singleton values. A common independent uniform p-th root rotation preserves the block products and conjugate moments. Its mean square is zero, so all nonconjugate moments vanish.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw.finite_square_stretched_phase_law`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerRelations](PrimePowerRelations.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters](SquarePhaseParameters.md)
