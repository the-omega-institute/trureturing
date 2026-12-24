# Weighted permutation sums, row operations and products

## Abstract

The weightings of the products over permutations that are invariant under row additions, or multiplicative, are the multiples, respectively the idempotent multiples, of the sign.

**Definition 1.1 (The weighted permutation sum).**

$$\forall R \in \operatorname{CommRing},\; \forall n \in \mathbb{N},\; \forall f \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right) \to R,\; \forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right),\; \left(d_{f}\right)\left(A\right) = \sum_{\sigma\in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right)} f\left(\sigma\right) \prod_{k\in \operatorname{Fin}\left(n\right)} A_{k,\sigma\left(k\right)}$$

*Formalization.* `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.weightedPermSum` (`✓ std3`).

*Citation.* Mohammad Hossein Jafari, Ali Reza Madadi (2023). *Generalized matrix functions, permutation matrices and symmetric matrices*. DOI: [10.2298/FIL2310119J](https://doi.org/10.2298/FIL2310119J). URL: <https://doi.org/10.2298/FIL2310119J>.

*Commentary.*

Let R be a commutative ring, n a natural number and f a function from the permutations of n letters to R. Row k contributes its entry in the column σ(k). The sign as weight gives the determinant, and the constant weight 1 gives the permanent. For complex matrices this is the generalized matrix function of Jafari and Madadi, who allow an arbitrary function on a subgroup of the symmetric group. Extending the function by zero gives a weight on all permutations. Here the entries and weights lie in any commutative ring.

**Theorem 1.2 (One row operation).**

$$\forall R \in \operatorname{CommRing},\; \forall n \in \mathbb{N},\; \forall f \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right) \to R,\; \forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; (i \ne j) \Rightarrow (\forall t \in R,\; (\forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right),\; \left(d_{f}\right)\left(\operatorname{updateRow}\left(A, i, A_{i}+t A_{j}\right)\right) = \left(d_{f}\right)\left(A\right)) \Leftrightarrow (\forall \sigma\in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right), t(f\left(\sigma\right)+f\left(\sigma \operatorname{swap}\left(i, j\right)\right)) = 0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.weightedPermSum_rowAdd_invariant_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here updateRow(A, i, v) is A with row i replaced by v, swap(i, j) is the transposition, and the product σ swap(i, j) applies the transposition first.

The sum is linear in row i, so the operation changes it by t times its value on the matrix in which row i is replaced by row j. For the forward direction take the matrix whose row k is the indicator of the columns σ(k) and σ(swap(i, j)(k)). Its rows i and j agree, so the replacement does nothing, and exactly the two permutations σ and σ swap(i, j) are supported on it. Its weighted sum is therefore f(σ) + f(σ swap(i, j)). Conversely, when rows i and j agree, σ and σ swap(i, j) have equal products, and this pairing has no fixed point, so the terms cancel in pairs. No division by 2 is used. The hypothesis that i and j differ is needed: for i = j the operation multiplies row i by 1 + t, and for one letter over the integers modulo 2 with f(1) = 1 and t = 1 the right-hand condition holds because 2 = 0, while the sum of the matrix (1) changes from 1 to 0.

**Theorem 1.3 (All row additions).**

$$\forall R \in \operatorname{CommRing},\; \forall n \in \mathbb{N},\; \forall f \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right) \to R,\; (\forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; (i \ne j) \Rightarrow (\forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right),\; \left(d_{f}\right)\left(\operatorname{updateRow}\left(A, i, A_{i}+A_{j}\right)\right) = \left(d_{f}\right)\left(A\right))) \Leftrightarrow (\exists c \in R,\; \forall \sigma\in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right), f\left(\sigma\right) = c \operatorname{sign}\left(\sigma\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.weightedPermSum_rowAdd_invariant_all_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar c is the value of f at the identity.

By the one-row criterion with t = 1, invariance says that multiplying a permutation on the right by any transposition changes the sign of f. Every permutation is a product of transpositions, so induction gives f(σ) = f(1) sign(σ). Conversely, the multiples of the sign satisfy every one-row criterion. For n at most 1 there are no operations and every f is a multiple of the sign. The criterion is a form of the classical uniqueness of the determinant among alternating multilinear functions of the rows. Invariance under all row additions makes the sum vanish on matrices with two equal rows.

**Theorem 1.4 (Products of matrices).**

$$\forall R \in \operatorname{CommRing},\; \forall n \in \mathbb{N},\; \forall f \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right) \to R,\; (\forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right),\; \forall B \in \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right),\; \left(d_{f}\right)\left(A B\right) = \left(d_{f}\right)\left(A\right) \left(d_{f}\right)\left(B\right)) \Leftrightarrow (\exists e \in R,\; (e e = e) \land (\forall \sigma\in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right), f\left(\sigma\right) = e \operatorname{sign}\left(\sigma\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.weightedPermSum_mul_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ratsiri Sanguanwong, Kijti Rodtes (2019). *The equality of generalized matrix functions on the set of all symmetric matrices*. DOI: [10.1016/j.laa.2018.12.009](https://doi.org/10.1016/j.laa.2018.12.009). URL: <https://arxiv.org/abs/1808.10338v1>.

*Acknowledgement.* Mohammad Hossein Jafari, Ali Reza Madadi (2023). *Generalized matrix functions, permutation matrices and symmetric matrices*. DOI: [10.2298/FIL2310119J](https://doi.org/10.2298/FIL2310119J). URL: <https://doi.org/10.2298/FIL2310119J>.

*Commentary.*

In the multiplicative case the weighted sum is e times the determinant.

Put e = f(1), the value at the identity matrix. Multiplicativity gives e e = e and shows that multiplying by e fixes every value. For distinct i and j, only the identity permutation is supported on the matrix obtained from the identity by adding row j to row i, so its value is e. Multiplying by this matrix on the left is the row addition, hence the sum is invariant under all row additions and f is a multiple of the sign, with factor f(1) = e. The converse is multiplicativity of the determinant together with e e = e. Idempotence cannot be dropped: over the integers modulo 4, twice the determinant takes the value 2 at the identity, and 2 is not 2 times 2. Close results are known for complex matrices, and no novelty is claimed. For a character of a subgroup as weight, Sanguanwong and Rodtes show that multiplicativity on symmetric matrices already forces the determinant. Jafari and Madadi prove this for every nonzero weight function on a subgroup (Corollary 4.8). Their hypotheses use fewer matrices. The statement here instead allows every commutative ring, where the idempotent factor e appears.

**Theorem 1.5 (The permanent).**

$$\forall R \in \operatorname{CommRing},\; \forall n \in \mathbb{N},\; (2 \le n) \Rightarrow (\operatorname{TFAE}\left(\exists i \in \operatorname{Fin}\left(n\right),\; \exists j \in \operatorname{Fin}\left(n\right),\; (i \ne j) \land (\forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right),\; \operatorname{permanent}\left(\operatorname{updateRow}\left(A, i, A_{i}+A_{j}\right)\right) = \operatorname{permanent}\left(A\right)), \forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; (i \ne j) \Rightarrow (\forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right),\; \operatorname{permanent}\left(\operatorname{updateRow}\left(A, i, A_{i}+A_{j}\right)\right) = \operatorname{permanent}\left(A\right)), \forall A \in \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right),\; \forall B \in \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), R\right),\; \operatorname{permanent}\left(A B\right) = \operatorname{permanent}\left(A\right) \operatorname{permanent}\left(B\right), 2 = 0\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.permanent_rowAdd_mul_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The operator TFAE says that the listed statements are pairwise equivalent. The permanent is the standard one, the sum over all permutations of the products of entries.

The permanent is the weighted sum with constant weight 1. The one-row criterion reads 1 + 1 = 0 for any pair of distinct rows. If the permanent is multiplicative then the constant 1 is a multiple of the sign, and comparing the identity with a transposition gives 1 = -1. If 2 = 0 the sign is constantly 1 in R, so the product criterion applies with e = 1. Two rows are needed: for n at most 1 the permanent equals the determinant over every ring, so it is multiplicative without 2 = 0. That the permanent and the determinant agree when 2 = 0 is standard.

## References

- Truth anchor: `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.permanent_rowAdd_mul_tfae`
- Truth anchor: `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.weightedPermSum`
- Truth anchor: `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.weightedPermSum_mul_iff`
- Truth anchor: `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.weightedPermSum_rowAdd_invariant_all_iff`
- Truth anchor: `D5/S3/Combinatorics/Permanental/WeightedPermutationSums.weightedPermSum_rowAdd_invariant_iff`
