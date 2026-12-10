# Stretched phase moments at powers of odd integers

## Abstract

A finite law on the block product-one subgroup has an exact stretched negative conjugate moment.

Let p and e be natural numbers with 1 < p, p odd, and e ≥ 2. Put h = p^e, q = p^(e+1), b = floor(h/2), s = floor(p/2), n = b + s, and m = floor(q/2) = pb + s. The phase coordinates run over I = {1, …, m}. For 1 ≤ r ≤ b, let B(r) be the set of coordinates whose residues modulo h are r or −r. Each B(r) has size p. The other s coordinates are singletons.

Put L = 2m/(pn + 2s), λ = (1 + L)/2, x = (1 − λs/m)/p, and α = λn/(2mx).

**Theorem 1.1 (Finite law on the block product-one subgroup).**

$$1 < L \land 1 < \lambda \land 0 < x < 1 \land 0 < \alpha < 1 \land \exists k, w, z, {(\forall a \in A, 0 \leq w\left(a\right)) \land \sum_{a \in A} w\left(a\right) = 1 \land (\forall a \in A, (\forall i \in I, \left|z\left(a, i\right)\right| = 1)) \land (\forall a \in A, \forall r, 1 \leq r \leq b \Rightarrow \prod_{i \in B\left(r\right)} z\left(a, i\right) = 1) \land (\forall i, j \in I, i \neq j \Rightarrow \sum_{a \in A} w\left(a\right) \cdot z\left(a, i\right) \cdot \overline{z\left(a, j\right)} = -\frac{\lambda}{2 \cdot m}) \land (\forall i, j \in I, \sum_{a \in A} w\left(a\right) \cdot z\left(a, i\right) \cdot z\left(a, j\right) = 0)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw.finite_stretched_phase_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here k is a natural number, A = Fin(k) indexes the atoms, w(a) is real, and z(a,i) is complex. The identity 2m − (pn + 2s) = p(b − s) gives L > 1. Since 1 < λ < L, the budget λ(pn + 2s) < 2m implies 0 < λn < 2mx. This gives x > 0 and 0 < α < 1. The numerator of x is less than one, so x < 1.

With probability x choose one root per group and copy it to every member. Within this branch use independent uniform p-th roots with probability 1 − α, and a uniform permutation of a labelled multiset with probability α. Since n is congruent to p − 1 modulo p, the multiset consists of complete copies of the p roots and one extra copy with the root 1 removed. Its sum is −1.

With probability 1 − x, independently permute the full set of roots in each size-p block and choose the singleton roots independently. The complete product of the roots is one for odd p. In the grouped branch the product on a block is the p-th power of its common root, also one.

In a uniform permutation of M labelled unit values with sum S, every ordered pair of distinct positions has the same conjugate moment. Summing over all such positions gives |S|² − M, which is divided by M(M − 1). The within-block moment from a complete permutation is −1/(p − 1), and the across-group moment from the multiset permutation is −1/n. The mixture gives x + (1 − x)(−1/(p − 1)) for the former case and xα(−1/n) for the latter. Both equal −λ/(2m).

Multiply every phase in an atom by a shared independent uniform p-th root. This preserves the block products and the conjugate moments. The nonconjugate moments acquire the mean square of the rotation, which is zero because squaring permutes the roots for odd p.

For the square law, take an odd integer p > 1, put q = p², b = floor(p/2), and set λ = 1 + 1/(2p). Take I = {1, …, floor(q/2)} and let B(r) consist of the indices whose residues modulo p are r or −r. There are b blocks of size p and b singleton coordinates.

**Theorem 1.2 (Strict finite phase law at odd squares).**

$$1 < \lambda \land \exists k, w, z, {(\forall a \in A, 0 \leq w\left(a\right)) \land \sum_{a \in A} w\left(a\right) = 1 \land (\forall a \in A, (\forall i \in I, \left|z\left(a, i\right)\right| = 1)) \land (\forall a \in A, \forall r, 1 \leq r \leq b \Rightarrow \prod_{i \in B\left(r\right)} z\left(a, i\right) = 1) \land (\forall i, j \in I, i \neq j \Rightarrow \sum_{a \in A} w\left(a\right) \cdot z\left(a, i\right) \cdot \overline{z\left(a, j\right)} = -\frac{\lambda}{p^{2} - 1}) \land (\forall i, j \in I, \sum_{a \in A} w\left(a\right) \cdot z\left(a, i\right) \cdot z\left(a, j\right) = 0)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw.finite_square_stretched_phase_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The types of the atoms, weights, and complex coordinates are as above. In the correlated grouped law, choose a word of b roots and independently permute it on the blocks and the singletons, multiplying the singleton copy by −1. For b > 1, mix the all-one word and the word with exponents 0, 2, …, 2b − 2 so the expected squared norm of the sum is b²/(2b − 1). The geometric sum gives norm at most one for the spaced word with ζ = exp(2πi/p), while the all-one word has squared norm b².

For a word with sum S, a distinct pair on the same side has conjugate moment (|S|² − b)/(b(b − 1)), and a pair across the two sides has conjugate moment −|S|²/b² by independence. At the target squared norm both formulas give −1/(p − 2). For p = 3 the two groups have opposite unit phases, giving moment −1 directly.

Mix the correlated grouped law with independent uniform group roots, with conditional probability α = λp(p − 2)/((p − 1)(p + 1 − λ)) for the correlated law. Take the entire grouped branch with probability x = (1 − λ/(p + 1))/p, and use the independent full-root permutation branch with probability 1 − x. The probabilities α and x lie strictly between zero and one. The within-block moment is x − (1 − x)/(p − 1) and the distinct-group moment is −xα/(p − 2). Both are −λ/(p² − 1).

The constant roots on the blocks and the full-root permutations both have block product one. All coordinates have unit modulus, including the signed singleton values. A common independent uniform p-th root rotation preserves the block products and conjugate moments. Its mean square is zero, so all nonconjugate moments vanish.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw.finite_square_stretched_phase_law`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw.finite_stretched_phase_law`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerRelations](PrimePowerRelations.md)
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/SquarePhaseParameters](SquarePhaseParameters.md)
