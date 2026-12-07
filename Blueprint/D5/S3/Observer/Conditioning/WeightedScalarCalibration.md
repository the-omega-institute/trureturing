# The least common calibration error is determined by pairs

## Abstract

Which tolerance allows one scalar calibration to fit every observation in a family?

Take a nonempty family of real reference centers cᵢ with positive tolerance weights wᵢ. At a proposed tolerance M an observation admits the offsets k with |k−cᵢ|≤Mwᵢ. Write Fit(M) for existence of one offset admitted by every observation. Let G be the set of all |cᵢ−cⱼ|/(wᵢ+wⱼ), using all ordered pairs including equal indices. Assume G is bounded above, and let S be its supremum. The family can be infinite and its weights can approach zero. Distinct observations can share a center.

**Theorem 1.1 (A sharp threshold attained by a common scalar calibration).**

$$Fit(M) \Leftrightarrow S\le M$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/WeightedScalarCalibration.common_tolerance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an existing fit, the triangle inequality through k bounds each pairwise gap by M(wᵢ+wⱼ), so S≤M. Conversely every lower endpoint cᵢ−Mwᵢ is bounded above by every upper endpoint cⱼ+Mwⱼ. One upper endpoint bounds the whole nonempty set of lower endpoints. Their supremum lies in every closed interval. Taking M=S proves attainability even when no pair realizes its supremum. For example, with centers cₙ=1−1/(n+1) for n≥0 and weights one, S=1/2 and k=1/2 fits. Every finite pair gives a strictly smaller gap.

For a real affine error bᵢ−vᵢk with vᵢ nonzero, take cᵢ=bᵢ/vᵢ and wᵢ=1/|vᵢ|. For a finite nonempty family the criterion computes the minimum, over k, of maxᵢ |bᵢ−vᵢk|. Consider two experiments, one for each q in {11,13}. Write f=log 5, g=log q, τ=π/2000 and H=1000. The frozen repository declaration riemannHypothesis : RiemannHypothesis in D5.S3.Zeros.GRH puts the nontrivial zeros on the critical line, giving unit phase after removing the common p^(−1/2) from a prime factor. The observation model samples t uniformly on [H−r,H+r]. Given t, its two ±1 signs are independent. In both instruments the first mean is cos(ft). The delayed target second mean is cos((g+τ)t), and the spatial second mean is cos(gt+θ). Both experiments must use the same θ, which may depend on r.

Let V(r)=minθ max(TV₅,₁₁(r,θ),TV₅,₁₃(r,θ)). Equal first marginals give each pair TV equal to half the larger absolute error in its second mean or product mean. The two primed channels share only θ=Hτ=π/2 modulo 2π as an exact central match. Their sine derivatives there are nonzero. The symmetric-window Taylor expansion consequently localizes each optimal angle to θ=Hτ+kr² with bounded k. Write P=cos(fH), T=sin((g+τ)H), A=cos((g+τ)H)((g+τ)²−g²)/6, and K=−f sin(fH)τT/3. After dividing by r², the two errors for this prime have affine parts A−Tk and PA+K−PTk with uniform O(r²) remainders for bounded k. Apply the threshold to these four rows in total. The two second-mean rows attain the largest pairwise discrepancy, with strictly smaller values for all other pairs. Half that maximum gives lim(r→0⁺) V(r)/r²=0.0004383036941258761343 to the displayed precision. The expansion, localization and enclosures are recorded in the source computation. https://github.com/the-omega-institute/trureturing/issues/38334#issuecomment-7343921426

## References

- Truth anchor: `D5/S3/Observer/Conditioning/WeightedScalarCalibration.common_tolerance`
