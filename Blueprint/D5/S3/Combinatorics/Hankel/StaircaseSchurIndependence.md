# Staircase Schur vanishing over finite fields

## Abstract

Vanishing events for any finite same-parity selection of staircase Schur functions have a product count.

**Definition 1.1 (Finite specialization of complete homogeneous coordinates).**

$$\forall (F: Type) [\operatorname{Field}\left(F\right)] (N: \mathbb{N}) (h: \operatorname{Fin}\left(2N-1\right) \to F) (z: \mathbb{Z}),\quad\operatorname{coefficient}\left(h, z\right)=\begin{cases}1&z=0\\\operatorname{h}\left(z-1\right)&1\le z\le 2N-1\\0&z<0 \lor 2N-1<z\end{cases}$$

*Formalization.* `D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence.coefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ben Anzis and Shuli Chen and Yibo Gao and Jesse Kim and Zhaoqi Li and Rebecca Patrias (2016). *Jacobi–Trudi determinants over finite fields*. DOI: [10.48550/arXiv.1611.00216](https://doi.org/10.48550/arXiv.1611.00216). URL: <https://arxiv.org/pdf/1611.00216v1>.

*Commentary.*

An assignment h gives one coordinate h(z−1) for each positive index z up to 2N−1. The sample length uses natural-number subtraction, so N=0 gives an empty sample. The index zero contributes one. Negative indices and indices beyond the sample contribute zero.

**Definition 1.2 (Staircase Jacobi–Trudi determinant).**

$$\forall (F: Type) [\operatorname{Field}\left(F\right)] (a: \mathbb{Z} \to F) (k: \mathbb{N}),\quad\operatorname{staircaseDet}\left(a, k\right)=\operatorname{det}\left[a_{k-2i+j}\right]_{i,j: \operatorname{Fin}\left(k\right)}$$

*Formalization.* `D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence.staircaseDet` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ben Anzis and Shuli Chen and Yibo Gao and Jesse Kim and Zhaoqi Li and Rebecca Patrias (2016). *Jacobi–Trudi determinants over finite fields*. DOI: [10.48550/arXiv.1611.00216](https://doi.org/10.48550/arXiv.1611.00216). URL: <https://arxiv.org/pdf/1611.00216v1>.

*Commentary.*

For an integer-indexed sequence a, the determinant uses zero-based row and column indices. When a is the finite specialization h with k at most N, the largest needed index is 2k−1. This is the Jacobi–Trudi determinant for the partition (k,k−1,…,1).

**Theorem 1.3 (Exact joint pattern count for Conjecture 8.7).**

$$\begin{aligned}&\forall (F: Type) [\operatorname{Field}\left(F\right)] [\operatorname{Fintype}\left(F\right)] (N: \mathbb{N}) (S,Z: \operatorname{Finset}\left(\mathbb{N}\right)) (p: \operatorname{Fin}\left(2\right)) (q: \mathbb{N}),\\&(q=\left|F\right| \land 1\le N \land Z\subseteq S \land (\forall k\in S, 1\le k\le N \land k\equiv p\pmod{2}))\\&\longrightarrow \left|\left\{h: \operatorname{Fin}\left(2N-1\right) \to F \mid \forall k\in S, (\operatorname{staircaseDet}\left(\operatorname{coefficient}\left(h\right), k\right)=0\iff k\in Z)\right\}\right|=q^{2N-1-\left|S\right|}(q-1)^{\left|S\right|-\left|Z\right|}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence.joint_pattern_card` (`✓ std3`). ∎

*Resolves.* `Problems/anzis-staircase-schur-independence` (proved) by `D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence.joint_pattern_card`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"anzis-staircase-schur-independence","declaration_gid":"D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence.joint_pattern_card","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ben Anzis and Shuli Chen and Yibo Gao and Jesse Kim and Zhaoqi Li and Rebecca Patrias (2016). *Jacobi–Trudi determinants over finite fields*. DOI: [10.48550/arXiv.1611.00216](https://doi.org/10.48550/arXiv.1611.00216). URL: <https://arxiv.org/pdf/1611.00216v1>.

*Acknowledgement.* Paul Barry (2012). *On the Hurwitz Transform of Sequences*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL15/Barry5/barry223.pdf>.

*Acknowledgement.* Mario García-Armas and Sudhir R. Ghorpade and Samrith Ram (2011). *Relatively prime polynomials and nonsingular Hankel matrices over finite fields*. URL: <https://arxiv.org/pdf/1011.1760v1>.

*Commentary.*

Fix any finite field F of cardinality q and any positive natural N. Let S be a finite set of indices between 1 and N with one common residue modulo two, and let Z be a subset of S. The same h is used at every selected index. The formula includes an empty selection, N=1, and finite fields of characteristic two.

The unit-constant even series A and the odd series B give a finite triangular bijection from B to the coefficients of B/A. Barry’s Hurwitz transform gives leading Hankel determinants on the quotient coefficients, starting at index zero for odd staircases and at index one for even staircases.

The leading Hankel recurrence is that of García-Armas, Ghorpade, and Ram. If r is the last nonsingular order before n, the previous statuses depend only on moments below r+n−1. A nonsingular leading solve uses moments only below that pivot, and the subsequent zero run is equivalent to earlier residual equations. The pivot gives one zero choice and q−1 nonzero choices. Each unspecified status contributes a factor of q.

Dividing the count by the size of the shared sample space gives mutual independence of the vanishing events in each parity family.

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence.coefficient`
- Truth anchor: `D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence.joint_pattern_card`
- Truth anchor: `D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence.staircaseDet`
