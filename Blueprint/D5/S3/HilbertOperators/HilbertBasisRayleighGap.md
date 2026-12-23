# Hilbert-basis Rayleigh gap

## Abstract

A weighted Parseval bound for the residual from a selected Hilbert-basis mode.

**Definition 1.1 (Weighted squared coordinates).**

Lean statement: `D5/S3/HilbertOperators/HilbertBasisRayleighGap.weightedMoment`

*Formalization.* `D5/S3/HilbertOperators/HilbertBasisRayleighGap.weightedMoment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a Hilbert basis indexed by the natural numbers, an extended nonnegative weight sequence w and a vector f, sum w(i) times the squared magnitude of the inner product of the i-th basis vector with f. The moment is an extended nonnegative real.

**Theorem 1.2 (Rayleigh bound and threshold equality).**

Lean statement: `D5/S3/HilbertOperators/HilbertBasisRayleighGap.rayleigh_gap`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/HilbertBasisRayleighGap.rayleigh_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let e be a real or complex Hilbert basis indexed by the natural numbers, and fix an index k. Let w be an extended nonnegative weight sequence with w(k) = a and w(i) ≥ b for i > k, where a and b are finite and 0 ≤ a ≤ b. If f is orthogonal to e(i) for i < k, its weighted moment is at least a times its squared norm plus (b − a) times the squared norm of the residual f − ⟨e(k), f⟩e(k). If a < b, the moment is at most a times the squared norm exactly when f equals ⟨e(k), f⟩e(k).

At index k the residual coordinate vanishes. Every other residual coordinate equals the corresponding coordinate of f, and all coordinates before k vanish by hypothesis. The pointwise weighted comparison sums to the stated bound by Parseval. The threshold is finite, so the positive gap coefficient forces the residual to vanish at threshold. On the selected line the moment has just the k-th contribution.

For nonnegative nondecreasing real weights λ, take a = λ(k) and b = λ(k+1). The estimate identifies a limiting Airy eigenline once the earlier modes have been removed and the limiting energy reaches the corresponding threshold. https://github.com/the-omega-institute/trureturing/issues/42163

## References

- Truth anchor: `D5/S3/HilbertOperators/HilbertBasisRayleighGap.rayleigh_gap`
- Truth anchor: `D5/S3/HilbertOperators/HilbertBasisRayleighGap.weightedMoment`
