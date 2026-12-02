# The sharp variance of an integer readout

## Abstract

How tightly can an integer-valued readout concentrate around a prescribed mean?

Take any finite family of integer counts Jᵢ with real weights wᵢ≥0 summing to one. Let m=ΣwᵢJᵢ be the mean and V=Σwᵢ(Jᵢ−m)² the variance. Fix an integer k with k≤m≤k+1 and put F=(m−k)(k+1−m). Let S mean that every positive-weight count belongs to {k,k+1}. Let A mean that there exists a mass p in [0,1] such that the law with masses p at k and 1−p at k+1 has mean m and variance F.

**Theorem 1.1 (Variance, equality support and an attaining law).**

$$F \le V \land (V=F \Leftrightarrow S) \land A$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/AdjacentCountVariance.variance_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an integer j the product (j−k)(j−k−1) is nonnegative. Its weighted sum is V−F. This sum vanishes precisely when each positive-weight term vanishes, giving exactly the support condition S. Choosing p=k+1−m attains F. For m=7/4 the probabilities at 1 and 2 are 1/4 and 3/4, with variance 3/16. At either endpoint of the mean interval the attaining readout is constant on its positive support.

In a repeated direction measurement, let E₁,…,Eᵣ be exchangeable ±1 signs representing errors in the same-axis tag, with r≥2 and each sign of mean h. Let J count their positive signs, so m=r(1+h)/2. Write v for the fractional part of m. The product of two distinct error signs has expectation [E(2J−r)²−r]/[r(r−1)]. The theorem gives its sharp minimum [r²h²+4v(1−v)−r]/[r(r−1)]. To attain it, sample the two adjacent counts and then select the indicated number of positive positions uniformly.

This finite calculation enters a comparison of one and two orthogonal turns, observed through a uniform 64-address gate. Each independent exposure samples one of the 380 zero ordinates γ in (500,1000] uniformly. The root declaration riemannHypothesis : RiemannHypothesis exported by module D5.S3.Zeros.GRH gives Re(ρ)=1/2, so the normalized prime factor at 2 is exp(−iγ log 2). The geometric experiment chooses an outer leg of length arctan(log 2/γ), observes the start and midpoint, and independently selects each axis from {1,i} with equal probabilities. The moving path retains its address with probability 1−500⁻³. The plateau instrument uses the product of two directional factors for each height. With a common clock, the moving instrument has tag reliability h=1/2 and the plateau instrument can choose its own reliability to fit. In this experiment, the smallest bound on absolute within-exposure pair covariance permitting identical click and tag laws first rises above its two-tag value at 3,954,638,650,044 tags. The experiment also assumes that the joint tag errors are independent of the physical direction choice and the clicks. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7348203413

The four direction settings are (1,1),(1,i),(i,1),(i,i). For each of the 64 uniform native addresses (l,r), take the squared normalized overlap X of l(1+zi)r̄ with [1+(√2−1)i]h for the selected coordinate h. The conditional click probability is (8/15)(1+3X−4X²). The marginal q is 19/30 for each coordinate. Retain the address with probability ρ=1−500⁻³ and redraw uniformly otherwise. Multiplying the two conditional means at a common address and averaging gives moving covariances ρ(21−144u+136u²)/900 for equal axes and ρ(−3+8u²)/900 for different axes, where u=z²/(1+z²). The two independent click draws are conditioned on the retained addresses. The verifier enumerates all four pairs at five slopes, determining both numerator polynomials of degree at most four.

For each sampled γ let e=arctan(log(2)/γ), ℓ=arctan((1+√2)log(2)/γ), z=tan(e/2)tan(ℓ/2). Average u and u² over the 380 heights to get μ,ν. Set A=ρ(1−48μ/7+136ν/21), B=ρ(1−8ν/3). The two raw conditional double-click rates are q²+7A/300 and q²−B/300. Their average is M=q²+(7A−B)/600 and their half-difference is C=(7A+B)/600. The untagged probabilities for 11,10,01,00 are M,q−M,q−M,1−2q+M. Conditional on the ideal same-axis sign, the four probabilities add or subtract C with signs (+,−,−,+).

Write w=1/380. Matching the untagged mean while maximizing the plateau contrast gives C′=C−d. To compute d, let L=1−A+300d/7 and D=1−B+300d. The sharp high-retention boundary satisfies D=L−L²/(2w), with 0<L<w and 0<2D<w. Indeed the averaged off-diagonal retention loss is D, and the least diagonal retention is 1−w+w√(1−2D/w). At the minimum, one off-diagonal loss at a single height consumes the budget. The normalized diagonal and off-diagonal retentions are A−300d/7 and B−300d. They yield the same untagged mean as the moving pair. Bisection gives d≈1.0114704077807214×10⁻¹⁴ and C′≈0.01333333322662607. The plateau tag reliability that matches the moving signed contrast is p=tC/C′≈0.5000000000003793014, where t=1/2.

For r tags write v for the fractional part of r(1+p)/2 and Wᵣ=[r²p²+4v(1−v)−r]/[r(r−1)]. The minimum over joint laws of the allowed absolute pair covariance is max((p²−t²)/2,Wᵣ−t²). The threshold thus compares Wᵣ with (p²+t²)/2. Every exchangeable law on r+1 signs restricts to a law on r signs with the same pair moment, so Wᵣ is nondecreasing. At r=3,954,638,650,043, the scaled difference r(r−1)[Wᵣ−(p²+t²)/2] belongs to (−0.665,−0.664). At r=3,954,638,650,044 it belongs to (0.835,0.836). These bounds and the two-tag budget 1.8965070297674×10⁻¹³ can be replayed from the zero ordinates and addresses at 244-bit precision. https://github.com/the-omega-institute/trureturing/issues/38432#issuecomment-7350546298

## References

- Truth anchor: `D5/S3/Observer/Conditioning/AdjacentCountVariance.variance_floor`
