# An interval-kernel cut gap

## Abstract

Connectedness gives positive crossing mass for any fractional cut with nondegenerate mean.

Write I for the unit interval and λ for its uniform measure. Connected(W) means positive cross integral on every measurable cut with two positive-measure sides. For a measurable f valued in I, F(W,f) is the integral of W(x,y) f(x)(1−f(y)) against the product λ law. The kernel is real-valued with all values in I.

**Theorem 1.1 (An interval-kernel cut gap).**

$$\begin{aligned}W : I^2\to I, Measurable(W), Connected(W), \gamma > 0\\\implies \exists \rho > 0, \forall f : I\to I, Measurable(f) \implies,\\\gamma \le Mean(f) \le 1-\gamma \implies F(W,f) \ge \rho.\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/KernelCutGap.unitInterval_uniform_fractionalCut_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Connectedness gives positive crossing mass for any fractional cut with nondegenerate mean. Weak compactness and approximation by simple rectangle kernels make the positivity uniform on balanced fractional cuts.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/KernelCutGap.unitInterval_uniform_fractionalCut_gap`
