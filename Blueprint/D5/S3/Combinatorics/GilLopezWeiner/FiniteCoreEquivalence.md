# Gil–Lopez–Weiner Conjecture 1(i)

## Abstract

A marked-core bijection proves the signed binomial identity for positional 1324-avoidance.

For positive k, the coefficient of degree n in T(a,k) counts permutations of 1 through n with no subsequence of relative order 1324, whose maximum is exactly k positions to the right of a, and whose values below a are all to the right of the maximum. At zero distance, T(a,0) has only the degree-a term, with coefficient the number of 1324-avoiders of size a−1. In particular T(1,0) is X. The series f counts primitives by size minus one, so X times f is T(1,1).

**Definition 1.1 (Bijection with a marked core and an unmarked tuple).**

$$\forall a \in \mathbb{N},\; \forall k \in \mathbb{N},\; \forall n \in \mathbb{N},\; 1 \le a \Rightarrow \operatorname{Equiv}\left(\operatorname{countedWords}\left(a, k, n\right), \operatorname{CoreAndUnmarked}\left(a, k, n\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/GilLopezWeiner/FiniteCoreEquivalence.countedWordsEquivCoreAndUnmarked` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Juan B. Gil, Oscar A. Lopez, and Michael D. Weiner (2024). *A positional statistic for 1324-avoiding permutations*. DOI: [10.46298/dmtcs.12629](https://doi.org/10.46298/dmtcs.12629). URL: <https://arxiv.org/html/2311.18227v3#Thmconjecture1>.

*Commentary.*

countedWords(a,k,n) is the finite class at positive distance. At zero distance it contains the avoiders of length a that start with a when n equals a and is empty otherwise. CoreAndUnmarked(a,k,n) records the number j of marked slots, their j positions among k, the unmarked primitive tuple in slot order of total added length d, and the all-marked core of length n−d.

Remove values below a and factor the skeleton into primitive permutations. Attach each removed value to the next old suffix letter on its right, or to the trailing word if none lies to its right. A factor with an attachment is marked. Old suffix values decrease between blocks and avoid 213. A 1324 with exactly one small letter would require an old 213 in the suffix. In a 1324 with two small letters, the increasing old pair lies in a marked block. With three small letters, the last small letter has an old successor precisely when it is nontrailing. An occurrence using four small letters depends only on their relative order. Together these facts give invariance of avoidance under deleting or restoring unmarked factors and relabeling the old values. The empty primitive tuple leaves only the maximum and the trailing word.

**Theorem 1.2 (The signed binomial identity in every degree).**

$$\forall a \in \mathbb{N},\; \forall k \in \mathbb{N},\; 1 \le a \Rightarrow \left(a \le k \Rightarrow \left(\forall n \in \mathbb{N},\; \operatorname{coeff}\left(n, \sum_{j \in \operatorname{range}\left(k + 1\right)} ((-1)^{j} \cdot \operatorname{choose}\left(k, j\right) \cdot f^{j} \cdot \operatorname{T}\left(a, k - j\right))\right) = 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GilLopezWeiner/FiniteCoreEquivalence.gilLopezWeinerConjectureOne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Juan B. Gil, Oscar A. Lopez, and Michael D. Weiner (2024). *A positional statistic for 1324-avoiding permutations*. DOI: [10.46298/dmtcs.12629](https://doi.org/10.46298/dmtcs.12629). URL: <https://arxiv.org/html/2311.18227v3#Thmconjecture1>.

*Commentary.*

Taking cardinalities in the bijection gives the forward weighted binomial transform of the core series. A marked slot consumes at least one of the a−1 small values, so the core series vanishes at every index at least a. Inverting the forward transform with weight −f yields Conjecture 1(i) in the integer formal power series ring. The summand at j = k uses the prescribed T(a,0).

## References

- Truth anchor: `D5/S3/Combinatorics/GilLopezWeiner/FiniteCoreEquivalence.countedWordsEquivCoreAndUnmarked`
- Truth anchor: `D5/S3/Combinatorics/GilLopezWeiner/FiniteCoreEquivalence.gilLopezWeinerConjectureOne`
