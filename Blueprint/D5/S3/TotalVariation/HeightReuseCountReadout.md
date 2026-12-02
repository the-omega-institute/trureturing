# Decoding the reuse count after discarding the labels

## Abstract

If a detector retains only the number of agreements, can it still recover how many gates reused their phase?

Fix d gates and an arbitrary law w on labelled reuse masks r. Given any mask, each gate draws two independent uniform circle phases θ and φ, independently across gates. Its first sign is prepared with mean cos θ. For a reused gate the second sign is prepared with mean cos θ using an independent coin; for a refreshed gate its mean is cos φ using an independent coin. All preparation coins are conditionally independent given the mask and phases. Averaging cos θ and cos² θ gives the ideal agreement probabilities 1/2 on refresh and 3/4 on reuse. The recorded data are the count probabilities qₖ, for k=0 through d. This homogeneous phase experiment is the limiting model described in the six-prime source. The shared-height finite octaves have their own joint observation laws. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615

For each k form Pₖ(X)=(3−2X)^(d−k)(2X−1)^k. Write h(r) for the number of reused gates in mask r. Its probability of having size m is the sum of wᵣ over h(r)=m. No symmetry assumption on w is needed. The formula also holds for arbitrary signed real weights by linearity.

**Theorem 1.1 (The polynomial recovered from the count histogram).**

$$\sum_{k} q_{k}P_{k}(X) = \sum_{r} w_{r}X^{\operatorname{h}\left(r\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/HeightReuseCountReadout.count_law_reconstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assign a disagreement the linear polynomial 3−2X and an agreement 2X−1. At a refreshed gate their conditional expectation is 1. At a reused gate it is X. For a fixed mask the bit laws factor across gates, so the expectation of the product is X raised to the reuse count. On grouping the same outcomes by their agreement count, the product assigned to count k is exactly Pₖ. Taking a mixture of masks proves the identity.

For two gates with the first always reused and the second always refreshed, q=(1/8,1/2,3/8). The three coefficient columns by increasing degree are (9,−12,4), (−3,8,−4), and (1,−4,4). Their weighted sum is (0,1,0): exactly one gate was reused. Exchanging the two gate labels gives the same count histogram.

For positive dimension put d=n+1. Let L have entry in row m and column k equal to the coefficient of Xᵐ in Pₖ. Define v(e)=½∑ₖ|eₖ| and let H consist of signed count errors of total mass zero. Then v(Le) is the total-variation error in the inferred reuse-count distribution. Let B be any real candidate upper bound.

**Theorem 1.2 (The sharp amplification of count errors).**

$$\forall B, (\forall e \in H, \operatorname{v}\left(Le\right) \le B\operatorname{v}\left(e\right)) \iff 4\cdot5^{n} \le B$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/HeightReuseCountReadout.count_inverse_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In column k the coefficient of degree m has sign (−1)^(m+k) whenever it is nonzero. The column's sum of absolute coefficients is 5^(d−k)3^k. Thus the largest column norm is 5^d at k=0. For k≥1 it is at most 3·5^(d−1). The half-distance between any two distinct columns is at most half the sum of these bounds. Columns zero and one have opposite coefficient signs at every degree and attain equality. The signed unit error moving a unit from one agreement to zero therefore realizes 4·5^(d−1). The signed zero-mass column criterion transfers this pairwise maximum to every count error. The maximum is positive, so each negative B fails on the same unit contrast.

With two gates the extremal column difference is (12,−20,8), with half-norm 20. With six gates the gain is 12,500, the same as for the full labelled phase-torus decoder. The count decoder recovers the seven weights for the numbers of reuses from zero through six. Masks of the same size have the same count response.

## References

- Truth anchor: `D5/S3/TotalVariation/HeightReuseCountReadout.count_inverse_gain`
- Truth anchor: `D5/S3/TotalVariation/HeightReuseCountReadout.count_law_reconstruction`
- Dependency: [D5/S3/TotalVariation/HeightReuseInverseGain](HeightReuseInverseGain.md)
