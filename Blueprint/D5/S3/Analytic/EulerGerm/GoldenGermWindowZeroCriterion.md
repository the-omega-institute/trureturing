# Golden Germ Window Zero Criterion

## Abstract

RH confines golden-window zeros away from the residual zero set, with a conditional right-half-strip converse.

**Theorem 1.1 (RH confines surviving window zeros to the pulled-back critical line).**

$$RiemannHypothesis \Rightarrow \left(\forall G \in \mathbb{C} \to \mathbb{C}, s \in \mathbb{C},\; \frac{1}{2 \cdot \varphi^{3}} < \Re{s} \Rightarrow \left(\Re{s} < \frac{1}{\varphi^{2}} \Rightarrow \left(\operatorname{riemannZeta}\left(\varphi^{2} \cdot s\right) \cdot \operatorname{riemannZeta}\left(\varphi^{3} \cdot s\right) \cdot \operatorname{riemannZeta}\left(2 \cdot \varphi^{2} \cdot s\right)^{-1} \cdot \operatorname{riemannZeta}\left(2 \cdot \varphi^{3} \cdot s\right)^{-1} \cdot \operatorname{riemannZeta}\left(\left(2 \cdot \varphi^{2} + \varphi^{3}\right) \cdot s\right) \cdot G\left(s\right) = 0 \Rightarrow \left(G\left(s\right) \ne 0 \Rightarrow \Re{s} = \frac{1}{2 \cdot \varphi^{2}}\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermWindowZeroCriterion.golden_window_zero_on_line_of_rh` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an arbitrary residual function G, a zero of the displayed continued product in the open golden window lies on the pulled-back critical line whenever G is nonzero at that point.

The proof isolates the zeta factors. The phi-squared factor uses the frozen theorem D5/S3/Zeros/GRH.riemannHypothesis to put its nontrivial zeta zero on the critical line, and the remaining factors are excluded by the strict window bounds and Mathlib's zeta nonvanishing theorem.

The conclusion applies to any residual G that is nonzero at the given point, including the third-order residual wherever it is nonzero.

**Theorem 1.2 (Window confinement conditionally excludes right-half-strip zeros).**

$$\forall G \in \mathbb{C} \to \mathbb{C},\; \left(\forall rho \in \mathbb{C},\; \operatorname{riemannZeta}\left(rho\right) = 0 \Rightarrow \left(\frac{1}{2} < \Re{rho} \Rightarrow \left(\Re{rho} < 1 \Rightarrow G\left(\frac{rho}{\varphi^{2}}\right) \ne 0\right)\right)\right) \Rightarrow \left(\left(\forall s \in \mathbb{C},\; \frac{1}{2 \cdot \varphi^{3}} < \Re{s} \Rightarrow \left(\Re{s} < \frac{1}{\varphi^{2}} \Rightarrow \left(\operatorname{riemannZeta}\left(\varphi^{2} \cdot s\right) \cdot \operatorname{riemannZeta}\left(\varphi^{3} \cdot s\right) \cdot \operatorname{riemannZeta}\left(2 \cdot \varphi^{2} \cdot s\right)^{-1} \cdot \operatorname{riemannZeta}\left(2 \cdot \varphi^{3} \cdot s\right)^{-1} \cdot \operatorname{riemannZeta}\left(\left(2 \cdot \varphi^{2} + \varphi^{3}\right) \cdot s\right) \cdot G\left(s\right) = 0 \Rightarrow \left(G\left(s\right) \ne 0 \Rightarrow \Re{s} = \frac{1}{2 \cdot \varphi^{2}}\right)\right)\right)\right) \Rightarrow \left(\forall rho \in \mathbb{C},\; \operatorname{riemannZeta}\left(rho\right) = 0 \Rightarrow \left(\frac{1}{2} < \Re{rho} \Rightarrow \left(\Re{rho} < 1 \Rightarrow False\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenGermWindowZeroCriterion.golden_window_zero_right_half_strip_converse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here again G is arbitrary. The hResidual premise requires G to survive at every pulled-back zeta zero in the right half of the critical strip.

Given that premise and the displayed window-confinement implication, scaling a hypothetical right-half-strip zero by one over phi squared produces a window zero. Confinement then forces the original real part to equal one half, a contradiction.

For the actual zeta function the critical-line theorem excludes every zero in this open half-strip, so the universal survival condition there holds vacuously.

## References

- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermWindowZeroCriterion.golden_window_zero_on_line_of_rh`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenGermWindowZeroCriterion.golden_window_zero_right_half_strip_converse`
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
