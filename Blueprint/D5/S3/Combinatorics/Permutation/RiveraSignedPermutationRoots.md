# Rivera's Conjecture 1.4

## Abstract

Divisibility forced by a vanishing signed sum of permutation roots.

**Definition 1.1 (Signed sum of permutation roots).**

$$\forall k \in \mathbb{N},\; \forall c \in \mathbb{N},\; \operatorname{signedRoots}\left(k, c\right) = \sum_{sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(c\right)\right), sigma^{k} = 1} \operatorname{sign}\left(sigma\right)$$

*Formalization.* `D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots.signedRoots` (`✓ std3`).

*Citation.* Luis Manuel Rivera (2026). *On the parity of kth roots of permutations*. DOI: [10.48550/arXiv.2611.38356](https://doi.org/10.48550/arXiv.2611.38356). URL: <https://arxiv.org/html/2611.38356v1>.

*Commentary.*

The permutations act on Fin c. Each permutation whose kth power is the identity contributes its integer sign once.

**Theorem 1.2 (Divisibility when the signed sum vanishes).**

$$\forall k \in \mathbb{N},\; \forall c \in \mathbb{N},\; 0 < k \Rightarrow \left(\operatorname{Even}\left(k\right) \Rightarrow \left(2 \le c \Rightarrow \left(\operatorname{signedRoots}\left(k, c\right) = 0 \Rightarrow c \cdot (c - 1) \mid k\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots.result` (`✓ std3`). ∎

*Resolves.* `Problems/rivera-2026-parity-permutation-roots-conjecture-1-4` (proved) by `D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rivera-2026-parity-permutation-roots-conjecture-1-4","declaration_gid":"D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Luis Manuel Rivera (2026). *On the parity of kth roots of permutations*. DOI: [10.48550/arXiv.2611.38356](https://doi.org/10.48550/arXiv.2611.38356). URL: <https://arxiv.org/html/2611.38356v1>.

*Acknowledgement.* Christian Krattenthaler and Thomas W. Müller (2014). *Truncated versions of Dwork's lemma for exponentials of power series and p-divisibility of arithmetic functions*. DOI: [10.48550/arXiv.1412.7014](https://doi.org/10.48550/arXiv.1412.7014). URL: <https://arxiv.org/html/1412.7014v2>.

*Commentary.*

The signed cycle index expresses the exponential coefficient in degree c as the signed sum divided by c factorial. In the coefficient calculation, partitions include the fixed points. The cycle-type cardinality formula supplies the factorial and powers of cycle lengths that occur in the denominator.

Fix a prime p and put h equal to p raised to one more than the p-adic valuation of k. Replace the test that a cycle length divides k by the same test on its prime-to-p part. The resulting exponential has coefficients with denominators coprime to p by the local Dieudonne-Dwork criterion. The difference of the two logarithms is supported in degrees divisible by h.

For residue r equal to zero or one, multiply the original exponential coefficient in degree hq+r by h to the q times q factorial. Its reduction modulo p is the qth power of the sign of the linear term of the rescaled correction, and is nonzero. Hence a zero coefficient implies that neither c nor c-1 is divisible by h. Applying this at each prime and using the coprimality of c and c-1 gives the result.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots.result`
- Truth anchor: `D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots.signedRoots`
- Dependency: [D5/S1/Recurrence/Algebraic/DoldExponentialIntegrality](../../../S1/Recurrence/Algebraic/DoldExponentialIntegrality.md)
