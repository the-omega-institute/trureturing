# The affine panmagic rank

## Abstract

The affine panmagic span fills the real panmagic space exactly at prime Pólya orders.

**Definition 1.1 (Affirmative affine alternative).**

Lean statement: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.claim`

*Formalization.* `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.claim` (`✓ std3`).

*Citation.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

Koshkin and Lee ask in Section 8 (arXiv PDF page 16) whether this is possible. “it is a priori possible that panmagic permutation matrices (or already affine ones) span the entire space of panmagic squares for Polya n. Do they?” The affine clause is encoded over the reals. For each order n greater than one and divisible by neither 2 nor 3, a real matrix belongs to the span of the affine panmagic permutation matrices if and only if it has one common sum along all rows, all columns and both toroidal diagonal families. The matrix of a permutation sends the jth basis vector to the basis vector indexed by its image.

**Theorem 1.2 (Rank over the reals).**

Lean statement: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_span_rank_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_span_rank_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

For every Pólya order n, the real dimension of the affine span is the product of the local factors over the prime powers exactly dividing n. The local factor for p to the power e is one plus (p minus one) times (p minus three) times the sum of p to the power 2j over 0 ≤ j < e. Fourier inversion over the intercept identifies the span with the modes whose column frequency equals minus the slope times the row frequency. At each prime power the count separates the zero frequency and the successive valuations of the row frequency. The Chinese remainder theorem multiplies the local counts.

**Theorem 1.3 (Prime-order characterization).**

Lean statement: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_spans_iff_prime`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_spans_iff_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

For every Pólya order n, the affine span equals the real panmagic space if and only if n is prime. The full space permits the zero pair and pairs for which both frequencies, their sum and their difference are nonzero. Over a prime residue field every allowed nonzero pair gives a slope with both neighbors invertible. In a composite order the frequency pair with row frequency 1 and column frequency the least prime divisor requires a nonunit slope.

**Theorem 1.4 (Order 25 refutes the affine alternative).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

The affine rank at order 25 is 209. The real panmagic space has dimension 529. The question about the span of all panmagic permutations is separate.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_span_rank_formula`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_spans_iff_prime`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.claim`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.result`
- Dependency: [D5/S3/Combinatorics/Permutations/PanmagicSupportCount](PanmagicSupportCount.md)
