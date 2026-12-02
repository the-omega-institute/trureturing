# Bouthat–Tripathi Problem 2

## Abstract

Two-sided subset orbits and failure of eventual global log-concavity.

**Definition 1.1 (Two-sided subset orbit count).**

$$\operatorname{T}\left(n, k\right) = \lvert\{A \subseteq S_{n} \mid \lvert A\rvert=k\}/\sim\rvert$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.T` (`✓ std3`).

*Citation.* Ludovick Bouthat and Raghavendra Tripathi (2025). *Number of orbits of k-subsets of permutations*. DOI: [10.48550/arXiv.2508.07463](https://doi.org/10.48550/arXiv.2508.07463). URL: <https://arxiv.org/abs/2508.07463v1>.

*Commentary.*

The finite subsets of permutations of Fin n have cardinality k. The direct product acts by left multiplication and inverse right multiplication. Inversion ranges over all right multipliers, so the quotient identifies exactly the two-sided translates in Section 1.1.

**Definition 1.2 (Floor index).**

$$\left(k_{n}\right)\left(x\right) = \left\lfloor\frac{n!}{2} + x \cdot \sqrt{\frac{n!}{4}}\right\rfloor$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.floorIndex` (`✓ std3`).

*Citation.* Ludovick Bouthat and Raghavendra Tripathi (2025). *Number of orbits of k-subsets of permutations*. DOI: [10.48550/arXiv.2508.07463](https://doi.org/10.48550/arXiv.2508.07463). URL: <https://arxiv.org/abs/2508.07463v1>.

*Commentary.*

Both divisions inside the floor are real divisions. The floor returns an integer.

**Definition 1.3 (Normalization).**

$$\Lambda_{n} = \frac{\operatorname{choose}(n!, \left\lfloor\frac{n!}{2}\right\rfloor)}{(n!)^{2}}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.normalization` (`✓ std3`).

*Citation.* Ludovick Bouthat and Raghavendra Tripathi (2025). *Number of orbits of k-subsets of permutations*. DOI: [10.48550/arXiv.2508.07463](https://doi.org/10.48550/arXiv.2508.07463). URL: <https://arxiv.org/abs/2508.07463v1>.

*Commentary.*

Here the binomial index uses natural division. The first display in Corollary 1.2 uses this central binomial normalization.

**Definition 1.4 (Normalized orbit profile).**

$$\begin{aligned}1 \le \left(k_{n}\right)\left(x\right) \le n! \implies \left(B_{n}\right)\left(x\right)&=\frac{\operatorname{T}\left(n, \left(k_{n}\right)\left(x\right)\right)}{\Lambda_{n}}\\\neg(1 \le \left(k_{n}\right)\left(x\right) \le n!) \implies \left(B_{n}\right)\left(x\right)&=0\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.B` (`✓ std3`).

*Citation.* Ludovick Bouthat and Raghavendra Tripathi (2025). *Number of orbits of k-subsets of permutations*. DOI: [10.48550/arXiv.2508.07463](https://doi.org/10.48550/arXiv.2508.07463). URL: <https://arxiv.org/abs/2508.07463v1>.

*Commentary.*

Corollary 1.2 uses the one-based interval [n!] for its zero extension. The underlying orbit count includes k = 0 as in Section 1.1.

**Definition 1.5 (Eventual global log-concavity).**

$$claim = (\exists N \in \mathbb{Z},\; \forall n \in \mathbb{N},\; N \le (n: \mathbb{Z}) \implies \forall x \in \mathbb{R},\; \forall y \in \mathbb{R},\; \forall t \in \mathbb{R},\; 0<t<1 \implies \left(B_{n}\right)\left(x\right)^{1 - t} \cdot \left(B_{n}\right)\left(y\right)^{t} \le \left(B_{n}\right)\left((1 - t) \cdot x + t \cdot y\right))$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.claim` (`✓ std3`).

*Citation.* Ludovick Bouthat and Raghavendra Tripathi (2025). *Number of orbits of k-subsets of permutations*. DOI: [10.48550/arXiv.2508.07463](https://doi.org/10.48550/arXiv.2508.07463). URL: <https://arxiv.org/abs/2508.07463v1>.

*Commentary.*

Problem 2 asks whether an integer N exists such that Bₙ is log-concave for every natural n at least N, and asks for the least such N if one exists.

**Theorem 1.6 (No integer threshold).**

$$\neg (\exists N \in \mathbb{Z},\; \forall n \in \mathbb{N},\; N \le (n: \mathbb{Z}) \implies \forall x \in \mathbb{R},\; \forall y \in \mathbb{R},\; \forall t \in \mathbb{R},\; 0<t<1 \implies \left(B_{n}\right)\left(x\right)^{1 - t} \cdot \left(B_{n}\right)\left(y\right)^{t} \le \left(B_{n}\right)\left((1 - t) \cdot x + t \cdot y\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.result` (`✓ std3`). ∎

*Resolves.* `Problems/bouthat-tripathi-2025-orbit-log-concavity-problem-2` (refuted) by `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bouthat-tripathi-2025-orbit-log-concavity-problem-2","declaration_gid":"D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ludovick Bouthat and Raghavendra Tripathi (2025). *Number of orbits of k-subsets of permutations*. DOI: [10.48550/arXiv.2508.07463](https://doi.org/10.48550/arXiv.2508.07463). URL: <https://arxiv.org/abs/2508.07463v1>.

*Commentary.*

For every n ≥ 3 write m = n!. The full set gives one orbit, and complements of singletons give one orbit by left transitivity. Complementation commutes with translation. The order of the relative permutation of an unordered pair is unchanged by translation or swapping the pair. A transposition and a 3-cycle paired with the identity therefore give distinct orbits of complements of size m−2. Consequently the middle count squared is one and the product of the adjacent counts is at least two. Tripathi (2025), cited in Section 1.1, already gives the exact two-subset count and complement symmetry.

At each of the three consecutive size indices m−2, m−1, m, subtract m/2 and divide by the positive scale √(m/4). The resulting equally spaced real arguments have exactly those floor indices. The same positive normalization occurs twice on either side of the midpoint inequality, so the strict discrete inequality refutes log-concavity. For each integer threshold choose n = max(3, N.toNat). The midpoint is √m − 2/√m and leaves the fixed-argument regime of Corollary 1.3.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.B`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.T`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.claim`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.floorIndex`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.normalization`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.result`
