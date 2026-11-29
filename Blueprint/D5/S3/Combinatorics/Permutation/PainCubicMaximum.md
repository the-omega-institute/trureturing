# Pain’s cubic permutation maximum

## Abstract

The maximum signed cubic displacement on a finite symmetric group.

**Definition 1.1 (Cubic displacement).**

$$\forall n \in \mathbb{N},\; \forall p \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{score}\left(p\right) = \sum _{i \in \operatorname{Fin}\left(n\right)} (\operatorname{IntCast}\left(\operatorname{val}\left(i\right)\right) - \operatorname{IntCast}\left(\operatorname{val}\left(\operatorname{p}\left(i\right)\right)\right))^{3}$$

*Formalization.* `D5/S3/Combinatorics/Permutation/PainCubicMaximum.score` (`✓ std3`).

*Citation.* Jean-Christophe Pain (2026). *Maxima of Partial Sums over the Symmetric Group*. DOI: [10.5281/zenodo.24472869](https://doi.org/10.5281/zenodo.24472869). URL: <https://math.colgate.edu/~integers/aa125/aa125.pdf>.

*Commentary.*

The score is the sum of the cubes of row index minus image index. Passing from the published one-based indices to Fin n subtracts one from both indices and preserves each signed difference.

**Definition 1.2 (The shift and reverse family).**

$$\forall n \in \mathbb{N},\; \forall s \in \mathbb{N},\; \forall p \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsShiftReverse}\left(s, p\right) \Leftrightarrow (\forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{val}\left(\operatorname{p}\left(i\right)\right) = \begin{cases}\operatorname{val}\left(i\right) + s & \operatorname{val}\left(i\right) < n - s\\n - 1 - \operatorname{val}\left(i\right) & n - s \le \operatorname{val}\left(i\right)\end{cases})$$

*Formalization.* `D5/S3/Combinatorics/Permutation/PainCubicMaximum.IsShiftReverse` (`✓ std3`).

*Citation.* Jean-Christophe Pain (2026). *Maxima of Partial Sums over the Symmetric Group*. DOI: [10.5281/zenodo.24472869](https://doi.org/10.5281/zenodo.24472869). URL: <https://math.colgate.edu/~integers/aa125/aa125.pdf>.

*Commentary.*

The formal definition takes any natural number s. In Pain’s published range 1 ≤ s ≤ floor(n/2), the one-line notation lists the images s+1 through n in increasing order, followed by s through 1 in decreasing order.

**Theorem 1.3 (Attainment and structure).**

$$\forall n \in \mathbb{N},\; (n = 1 \Rightarrow \left(\forall p \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{score}\left(p\right) = 0\right)) \land \left((2 \le n \Rightarrow \left(\exists s \in \mathbb{N},\; 1 \le s \land \left(s \le \operatorname{floor}\left(\frac{n}{2}\right) \land \left(\exists p \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{IsShiftReverse}\left(s, p\right) \land (\forall q \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{score}\left(q\right) \le \operatorname{score}\left(p\right))\right)\right)\right)) \land (3 \le n \Rightarrow \left(\forall p \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; (\forall q \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{score}\left(q\right) \le \operatorname{score}\left(p\right)) \Rightarrow \left(\exists s \in \mathbb{N},\; 1 \le s \land \left(3 \cdot s \le n + 1 \land \operatorname{IsShiftReverse}\left(s, p\right)\right)\right)\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/PainCubicMaximum.result` (`✓ std3`). ∎

*Resolves.* `Problems/pain-2026-cubic-permutation-maximum` (proved) by `D5/S3/Combinatorics/Permutation/PainCubicMaximum.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"pain-2026-cubic-permutation-maximum","declaration_gid":"D5/S3/Combinatorics/Permutation/PainCubicMaximum.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jean-Christophe Pain (2026). *Maxima of Partial Sums over the Symmetric Group*. DOI: [10.5281/zenodo.24472869](https://doi.org/10.5281/zenodo.24472869). URL: <https://math.colgate.edu/~integers/aa125/aa125.pdf>.

*Commentary.*

For n at least two, a member of Pain’s family with 1 ≤ s ≤ floor(n/2) attains the global maximum. Every maximizer for n at least three belongs to the family and satisfies 3s ≤ n+1. At n=1 the only score is zero.

For rows i<j with images a and b, the gain from swapping the images is 3(j−i)(b−a)(i+j−a−b). At a maximum this gain is nonpositive. The resulting pair inequalities force the least remaining image to occur at an endpoint of the remaining interval of rows.

When the endpoints coincide, the singleton counts as a left deletion. With distinct endpoints, a right deletion after h earlier right deletions requires at least 2h+2 remaining rows. If a left deletion immediately preceded it, the pair inequality comparing that left row with the current right row would give at most 2h+1 remaining rows. The right deletions therefore form an initial segment. If there are s > 0 right deletions, the last gives 3s ≤ n+1. The s=1 permutation has positive score when n is at least three, which excludes the identity. For n=2 the transposition and identity both score zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/PainCubicMaximum.IsShiftReverse`
- Truth anchor: `D5/S3/Combinatorics/Permutation/PainCubicMaximum.result`
- Truth anchor: `D5/S3/Combinatorics/Permutation/PainCubicMaximum.score`
