# Spectral minimax certificate on a short phase window

## Abstract

Ordered cosine defects in a short phase window admit a sharp edge-mixture minimax certificate.

**Theorem 1.1 (Ordered spectral-loss ratios and an alternating-error certificate).**

Lean statement: `D5/S3/Analytic/Asymptotics/SpectralWindowMinimax.spectral_window_minimax`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/SpectralWindowMinimax.spectral_window_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite index type, let w(i) be nonnegative real weights summing to one and let u(i) be real frequencies with |u(i)| ≤ 1. Set D(r) = 1−cos(r) and L(r) = ∑ᵢ w(i)(1−cos(r u(i))). For all 0 ≤ r ≤ π, one has 0 ≤ L(r) ≤ D(r). For all 0 < s ≤ t ≤ π, one also has L(s)D(t) ≤ L(t)D(s). For every p in [0,1], there exist two real frequencies bounded in absolute value by one and two nonnegative weights summing to one whose loss at every real r is pD(r).

Let A be an arbitrary real-valued function of time. Suppose 0 < s ≤ t ≤ π, 0 ≤ p ≤ 1, e ≥ 0, A(s)−pD(s) = e and A(t)−pD(t) = −e. Then max(|L(s)−A(s)|, |L(t)−A(t)|) ≥ e, while max(|pD(s)−A(s)|, |pD(t)−A(t)|) = e.

Cosine monotonicity bounds each loss by D(r). To compare loss ratios, fix a number a in [0,1]. The derivative of W(x) = a cos(ax) sin(x) − cos(x) sin(ax) is (1−a²)sin(ax)sin(x), which is nonnegative on [0,π/2]. Since W(0)=0, the derivative of sin(ax)/sin(x) is nonnegative at positive x ≤ π/2. Cross multiplication, squaring and the identity 1−cos(v)=2sin²(v/2) give the pointwise defect inequality. Summing with the nonnegative weights proves the ratio order.

The two-atom realization assigns weights 1−p and p to frequencies zero and one, respectively. A loss with both target errors strictly less than e would satisfy L(s)>pD(s) and L(t)<pD(t), contradicting the ratio order. The edge mixture attains e at the two specified times. Consequently, if this candidate also has error at most e throughout a window contained in [0,π] and containing s and t, it attains the minimax error e on that window. The individual cap supplies a saturation certificate as well. If A(t)−D(t)=e≥0, then the error of every such loss at t is at least e. The candidate with p=1 attains e at t.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/SpectralWindowMinimax.spectral_window_minimax`
