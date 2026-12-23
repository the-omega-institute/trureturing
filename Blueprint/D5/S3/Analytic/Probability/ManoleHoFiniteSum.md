# Original finite-sum order exactly six

## Abstract

The exact original Manole--Ho finite sums, their order-five witness and order-six identification.

The source is Manole and Ho, arXiv:2006.00704v1, Section 2.1, equation (2.2), with the nontriviality convention stated there and the lower witness of Appendix B.2. All five coordinates are real; x2 and y3 are unrestricted. No variance positivity is assumed.

**Definition 1.1 (First exact index set).**

$$\forall (r : \mathbb{N}), \forall (ell : \mathbb{N}), \forall (alpha_{1} : \mathbb{N}), \forall (alpha_{2} : \mathbb{N}), \forall (beta_{1} : \mathbb{N}), \forall (beta_{2} : \mathbb{N}), ((alpha_{1}, alpha_{2}), (beta_{1}, beta_{2})) \in A\left(r, ell\right) \iff (((alpha_{1} + beta_{1}) + (2 \cdot alpha_{2} + 2 \cdot beta_{2})) = ell) \land ((1 \leq (alpha_{1} + alpha_{2})) \land (((alpha_{1} + alpha_{2}) \leq r) \land ((beta_{1} + beta_{2}) \leq (r - (alpha_{1} + alpha_{2})))))$$

*Formalization.* `D5/S3/Analytic/Probability/ManoleHoFiniteSum.A` (`✓ std3`).

*Citation.* Tudor Manole; Nhat Ho (2020). *Uniform Convergence Rates for Maximum Likelihood Estimation under Two-Component Gaussian Mixture Models*. DOI: [10.48550/arXiv.2006.00704](https://doi.org/10.48550/arXiv.2006.00704). URL: <https://arxiv.org/html/2006.00704v1>.

*Commentary.*

All indices are natural. The finite enclosing rectangle adds no restriction: the weighted degree bounds each linear index by ell and each quadratic index by ell/2.

**Definition 1.2 (Second exact index set).**

$$\forall (r : \mathbb{N}), \forall (ell : \mathbb{N}), \forall (alpha_{1} : \mathbb{N}), \forall (alpha_{2} : \mathbb{N}), (alpha_{1}, alpha_{2}) \in B\left(r, ell\right) \iff ((alpha_{1} + 2 \cdot alpha_{2}) = ell) \land ((1 \leq (alpha_{1} + alpha_{2})) \land ((alpha_{1} + alpha_{2}) \leq r))$$

*Formalization.* `D5/S3/Analytic/Probability/ManoleHoFiniteSum.B` (`✓ std3`).

*Citation.* Tudor Manole; Nhat Ho (2020). *Uniform Convergence Rates for Maximum Likelihood Estimation under Two-Component Gaussian Mixture Models*. DOI: [10.48550/arXiv.2006.00704](https://doi.org/10.48550/arXiv.2006.00704). URL: <https://arxiv.org/html/2006.00704v1>.

*Commentary.*

The source upper bound on alpha1+alpha2 is retained.

**Definition 1.3 (Original finite sum).**

$$\forall (r : \mathbb{N}), \forall (ell : \mathbb{N}), \forall (p : \mathbb{R}), \forall (q : \mathbb{R}), \forall (c : \mathbb{R}), \forall (x_{1} : \mathbb{R}), \forall (x_{2} : \mathbb{R}), \forall (y_{1} : \mathbb{R}), \forall (y_{2} : \mathbb{R}), \forall (y_{3} : \mathbb{R}), ((q = (1 - p)) \land (c = \frac{p}{q})) \to (F\left(r, ell, p, (x_{1}, x_{2}, y_{1}, y_{2}, y_{3})\right) = (q \cdot \sum_{((alpha_{1}, alpha_{2}), (beta_{1}, beta_{2})) \in A\left(r, ell\right)} \frac{(c)^{alpha_{1}} \cdot ((c + 1))^{beta_{1}} \cdot (-x_{1})^{alpha_{1}} \cdot (x_{2})^{beta_{1}} \cdot (y_{2})^{alpha_{2}} \cdot (y_{3})^{beta_{2}}}{(2)^{(alpha_{2} + beta_{2})} \cdot alpha_{1}! \cdot alpha_{2}! \cdot beta_{1}! \cdot beta_{2}!} + p \cdot \sum_{(alpha_{1}, alpha_{2}) \in B\left(r, ell\right)} \frac{(x_{1})^{alpha_{1}} \cdot (y_{1})^{alpha_{2}}}{(2)^{alpha_{2}} \cdot alpha_{1}! \cdot alpha_{2}!}))$$

*Formalization.* `D5/S3/Analytic/Probability/ManoleHoFiniteSum.F` (`✓ std3`).

*Citation.* Tudor Manole; Nhat Ho (2020). *Uniform Convergence Rates for Maximum Likelihood Estimation under Two-Component Gaussian Mixture Models*. DOI: [10.48550/arXiv.2006.00704](https://doi.org/10.48550/arXiv.2006.00704). URL: <https://arxiv.org/html/2006.00704v1>.

*Commentary.*

Every power and factorial denominator is interpreted in the reals. For 1≤ell≤r, the weighted degree also implies that the total ordinary index sum is at most r.

**Definition 1.4 (Source nontriviality).**

$$\forall (x_{1} : \mathbb{R}), \forall (x_{2} : \mathbb{R}), \forall (y_{1} : \mathbb{R}), \forall (y_{2} : \mathbb{R}), \forall (y_{3} : \mathbb{R}), Nontrivial\left((x_{1}, x_{2}, y_{1}, y_{2}, y_{3})\right) \iff x_{1} \neq 0 \lor y_{1} \neq 0 \lor y_{2} \neq 0$$

*Formalization.* `D5/S3/Analytic/Probability/ManoleHoFiniteSum.Nontrivial` (`✓ std3`).

*Citation.* Tudor Manole; Nhat Ho (2020). *Uniform Convergence Rates for Maximum Likelihood Estimation under Two-Component Gaussian Mixture Models*. DOI: [10.48550/arXiv.2006.00704](https://doi.org/10.48550/arXiv.2006.00704). URL: <https://arxiv.org/html/2006.00704v1>.

*Commentary.*

Only x1, y1 and y2 determine nontriviality.

**Theorem 1.5 (Both original clauses).**

$$\forall (p : \mathbb{R}), ((0 < p) \land (p < \frac{1}{2})) \to ((\exists (x_{1} : \mathbb{R}), \exists (x_{2} : \mathbb{R}), \exists (y_{1} : \mathbb{R}), \exists (y_{2} : \mathbb{R}), \exists (y_{3} : \mathbb{R}), (x_{1} \neq 0 \lor y_{1} \neq 0 \lor y_{2} \neq 0) \land (\forall (ell : \mathbb{N}), ((1 \leq ell) \land (ell \leq 5)) \to (F\left(5, ell, p, (x_{1}, x_{2}, y_{1}, y_{2}, y_{3})\right) = 0))) \land (\forall (x_{1} : \mathbb{R}), \forall (x_{2} : \mathbb{R}), \forall (y_{1} : \mathbb{R}), \forall (y_{2} : \mathbb{R}), \forall (y_{3} : \mathbb{R}), (\forall (ell : \mathbb{N}), ((1 \leq ell) \land (ell \leq 6)) \to (F\left(6, ell, p, (x_{1}, x_{2}, y_{1}, y_{2}, y_{3})\right) = 0)) \to ((x_{1} = 0) \land ((y_{1} = 0) \land (y_{2} = 0)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/ManoleHoFiniteSum.original_order_exactly_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Adam Tauman Kalai; Ankur Moitra; Gregory Valiant (2010). *Efficiently learning mixtures of two Gaussians*. DOI: [10.1145/1806689.1806765](https://doi.org/10.1145/1806689.1806765). URL: <https://people.csail.mit.edu/moitra/docs/2g-full.pdf>.

*Commentary.*

The exhibited order-five tuple is (0,0,1,−p/(1−p),(1+p/(1−p))/2). The order-six conclusion is exactly x1=y1=y2=0, for every p in the entire open interval.

Kalai, Moitra and Valiant, Efficiently Learning Mixtures of Two Gaussians, Theorem 4 in the author-hosted full version, provide an older six-moment identification supplier. A common positive variance shift converts the signed source coordinates to actual mixtures. The theorem applies to distinct internal component pairs after a common scaling; if either pair coalesces, the vanishing third and fourth cumulants force the other pair to coalesce as well. Unequal fixed weights then determine the labels. The present source gives a repository-derived algebraic proof through the all-real classifier, with no independent novelty claim for this positive-weight interval conclusion. The separate all-real asymmetry extension is outside the positive-weight literature theorem.

The coefficient bridge evaluates the finite sums in degrees one through six. Writing c=p/(1−p), the resulting ell! F is the difference of the raw polynomial moments of p·(x1,y1)+(1−p)·((c+1)x2−c x1,y2+y3) and p·(0,0)+(1−p)·((c+1)x2,y3). Here a component (u,v) denotes polynomial moments: m0=1, m1=u, m2=u²+v, m3=u³+3uv, m4=u⁴+6u²v+3v², m5=u⁵+10u³v+15uv² and m6=u⁶+15u⁴v+45u²v²+15v³. This is an algebraic definition valid for every signed real v.

Both means are x2. The binomial shift by x2 preserves equality of all six moments. Set d=(x1−x2)/(1−p), e=−x2/(1−p), delta=y1−y2−y3, gamma=−y3, V=p y1+(1−p)(y2+y3) and W=(1−p)y3. The centered component means are ((1−p)d,−pd) and ((1−p)e,−pe); the centered component variances are (V+(1−p)delta,V−p delta) and (W+(1−p)gamma,W−p gamma). All eight scalar correspondences are supplied in the source.

For centered moments, k3=m3, k4=m4−3m2², k5=m5−10m2 m3 and k6=m6−15m2 m4−10m3²+30m2³. Their polynomial expansions are p(1−p) Cj(1−2p,d,delta), and similarly for (e,gamma). Cancellation is valid since p(1−p) is nonzero. The theorem phi_injective_iff is applied at 1−2p≠0 to obtain d=e and delta=gamma. These imply x1=0 and y1=y2; the original second moment then gives y1=y2=0. No variable branch is removed by dividing by a coordinate.

## References

- Truth anchor: `D5/S3/Analytic/Probability/ManoleHoFiniteSum.A`
- Truth anchor: `D5/S3/Analytic/Probability/ManoleHoFiniteSum.B`
- Truth anchor: `D5/S3/Analytic/Probability/ManoleHoFiniteSum.F`
- Truth anchor: `D5/S3/Analytic/Probability/ManoleHoFiniteSum.Nontrivial`
- Truth anchor: `D5/S3/Analytic/Probability/ManoleHoFiniteSum.original_order_exactly_six`
- Dependency: [D5/S3/Analytic/Probability/NormalizedCumulantInjectivity](NormalizedCumulantInjectivity.md)
