# The affine panmagic rank

## Abstract

The affine panmagic span fills the real panmagic space exactly at prime Pólya orders.

**Definition 1.1 (Pólya order).**

$$\forall n \in \mathbb{N},\; \operatorname{IsPolya}\left(n\right) \iff 1 < n \land \neg (2 \mid n) \land \neg (3 \mid n)$$

*Formalization.* `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.IsPolya` (`✓ std3`).

*Citation.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

A Pólya order exceeds one and is coprime to six.

**Definition 1.2 (Real panmagic matrices).**

$$\forall n \in \mathbb{N},\; n \neq 0 \implies \forall M \in \operatorname{Matrix}\left(\operatorname{ZMod}\left(n\right), \operatorname{ZMod}\left(n\right), \mathbb{R}\right),\; \operatorname{IsPanmagic}\left(n, M\right) \iff \exists c \in \mathbb{R},\; (\forall i \in \operatorname{ZMod}\left(n\right),\; \sum_{j \in \operatorname{ZMod}\left(n\right)} \operatorname{M}\left(i, j\right) = c) \land (\forall j \in \operatorname{ZMod}\left(n\right),\; \sum_{i \in \operatorname{ZMod}\left(n\right)} \operatorname{M}\left(i, j\right) = c) \land (\forall k \in \operatorname{ZMod}\left(n\right),\; \sum_{i \in \operatorname{ZMod}\left(n\right)} \operatorname{M}\left(i, i-k\right) = c) \land (\forall k \in \operatorname{ZMod}\left(n\right),\; \sum_{i \in \operatorname{ZMod}\left(n\right)} \operatorname{M}\left(i, k-i\right) = c)$$

*Formalization.* `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.IsPanmagic` (`✓ std3`).

*Citation.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

ZMod(n) is the ring of residues modulo n. The same real sum applies to every row, column, difference diagonal and sum diagonal.

**Definition 1.3 (Affine permutations).**

$$\forall n \in \mathbb{N},\; \forall a \in \operatorname{ZMod}\left(n\right)^{\times},\; \forall b \in \operatorname{ZMod}\left(n\right),\; \forall j \in \operatorname{ZMod}\left(n\right),\; \operatorname{affinePermutation}\left(n, a, b\right)(j) = aj+b$$

*Formalization.* `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affinePermutation` (`✓ std3`).

*Citation.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

The unit slope acts by multiplication, followed by translation by the intercept.

**Definition 1.4 (Affine permutation matrices).**

$$\forall n \in \mathbb{N},\; \forall a \in \operatorname{ZMod}\left(n\right)^{\times},\; \forall b \in \operatorname{ZMod}\left(n\right),\; \forall j \in \operatorname{ZMod}\left(n\right),\; \operatorname{affineMatrix}\left(n, a, b\right)e_{j} = e_{\operatorname{affinePermutation}\left(n, a, b\right)(j)}$$

*Formalization.* `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affineMatrix` (`✓ std3`).

*Citation.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

The column indexed by j is the standard basis vector at the image of j, as in Koshkin and Lee’s convention.

**Definition 1.5 (The affine panmagic generators).**

$$\forall n \in \mathbb{N},\; n \neq 0 \implies \forall M \in \operatorname{Matrix}\left(\operatorname{ZMod}\left(n\right), \operatorname{ZMod}\left(n\right), \mathbb{R}\right),\; M \in \operatorname{affinePanmagicMatrices}\left(n\right) \iff \exists a \in \operatorname{ZMod}\left(n\right)^{\times},\; \exists b \in \operatorname{ZMod}\left(n\right),\; M = \operatorname{affineMatrix}\left(n, a, b\right) \land \operatorname{IsPanmagic}\left(n, M\right)$$

*Formalization.* `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affinePanmagicMatrices` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

The generating set consists of the affine permutation matrices satisfying the panmagic condition.

**Definition 1.6 (The real affine span).**

$$\forall n \in \mathbb{N},\; n \neq 0 \implies \operatorname{affineSpan}\left(n\right) = \operatorname{span}_{\mathbb{R}}(\operatorname{affinePanmagicMatrices}\left(n\right))$$

*Formalization.* `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affineSpan` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

The span uses arbitrary real coefficients.

**Definition 1.7 (Affirmative affine alternative).**

$$claim \iff (\forall n \in \mathbb{N},\; (1 < n \land \neg (2 \mid n) \land \neg (3 \mid n)) \implies \forall M \in \operatorname{Matrix}\left(\operatorname{ZMod}\left(n\right), \operatorname{ZMod}\left(n\right), \mathbb{R}\right),\; (M \in \operatorname{affineSpan}\left(n\right) \iff \operatorname{IsPanmagic}\left(n, M\right)))$$

*Formalization.* `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.claim` (`✓ std3`).

*Citation.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

Koshkin and Lee ask in Section 8 (arXiv PDF page 16) whether this is possible. “it is a priori possible that panmagic permutation matrices (or already affine ones) span the entire space of panmagic squares for Polya n. Do they?” The affine clause is encoded over the reals.

**Theorem 1.8 (Rank over the reals).**

$$\forall n \in \mathbb{N},\; \operatorname{IsPolya}\left(n\right) \implies \operatorname{finrank}_{\mathbb{R}}(\operatorname{affineSpan}\left(n\right)) = \prod_{p \in \operatorname{primeFactors}\left(n\right)} \operatorname{localFactor}\left(p, \operatorname{factorization}\left(n, p\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_span_rank_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

Fourier inversion over the intercept identifies the span with the modes whose column frequency equals minus the slope times the row frequency. Each local factor counts the zero frequency and the successive valuations of the row frequency. The exponent is the multiplicity of the prime in the order. The Chinese remainder theorem multiplies the local counts.

**Theorem 1.9 (Prime-order characterization).**

$$\forall n \in \mathbb{N},\; \operatorname{IsPolya}\left(n\right) \implies ((\forall M \in \operatorname{Matrix}\left(\operatorname{ZMod}\left(n\right), \operatorname{ZMod}\left(n\right), \mathbb{R}\right),\; (M \in \operatorname{affineSpan}\left(n\right) \iff \operatorname{IsPanmagic}\left(n, M\right))) \iff \operatorname{Prime}\left(n\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_spans_iff_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

The full space permits the zero pair and pairs for which both frequencies, their sum and their difference are nonzero. Over a prime residue field each allowed nonzero pair gives a slope with both neighbors invertible. In composite orders the prime-power factors give strict affine rank loss against the full dimension.

**Theorem 1.10 (Order 25 refutes the affine alternative).**

$$\neg (\forall n \in \mathbb{N},\; (1 < n \land \neg (2 \mid n) \land \neg (3 \mid n)) \implies \forall M \in \operatorname{Matrix}\left(\operatorname{ZMod}\left(n\right), \operatorname{ZMod}\left(n\right), \mathbb{R}\right),\; (M \in \operatorname{affineSpan}\left(n\right) \iff \operatorname{IsPanmagic}\left(n, M\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.result` (`✓ std3`). ∎

*Resolves.* `Problems/koshkin-lee-affine-panmagic-span` (refuted) by `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"koshkin-lee-affine-panmagic-span","declaration_gid":"D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sergiy Koshkin, Jaeho Lee (2025). *Panmagic permutations and N-ary groups*. DOI: [10.46787/pump.v8i.4862](https://doi.org/10.46787/pump.v8i.4862). URL: <https://arxiv.org/abs/2606.22221v1>.

*Commentary.*

Substituting order 25 into the prime-order characterization refutes the universal assertion. The uniform affine rank formula evaluates to 209. The full space has dimension 529 because the four forbidden frequency lines meet pairwise only at the origin. The span of all panmagic permutations at composite orders remains unresolved here.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.IsPanmagic`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.IsPolya`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affineMatrix`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affinePanmagicMatrices`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affinePermutation`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affineSpan`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_span_rank_formula`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.affine_spans_iff_prime`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.claim`
- Truth anchor: `D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.result`
- Dependency: [D5/S3/Combinatorics/Permutations/PanmagicSupportCount](PanmagicSupportCount.md)
