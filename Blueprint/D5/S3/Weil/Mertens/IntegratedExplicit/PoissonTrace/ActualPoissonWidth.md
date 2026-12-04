# Exact prime responses at positive Poisson width

## Abstract

The complete centered zeta-zero trace has exact prime-two and prime-three responses at every positive Poisson width.

**Definition 1.1 (The complete cosine trace).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth.actualTrace`

*Formalization.* `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth.actualTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At positive Poisson width eta, the trace Y(t) sums cos(gamma*t)/(eta^2+gamma^2) over all nontrivial zero occurrences, with gamma the imaginary part of each zero. The enumeration includes both signs and retains analytic multiplicities. The trace omits the overall Poisson gain.

**Definition 1.2 (The response at one activation lag).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth.clippedRamp`

*Formalization.* `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth.clippedRamp` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At width eta and activation lag ell, the causal response is sinh(eta*max(0,t-ell))/eta. For eta>0 its value is zero through ell and its right derivative at ell exceeds the left derivative by one.

**Theorem 1.3 (Two prime responses and one smooth background).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth.exists_background`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth.exists_background` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each real eta>0 there exists one real C-infinity background B on (0,log 4). At every t in that interval, Y(t) equals B(t) plus the causal ramps at log 2 and log 3 with respective coefficients log(2)/sqrt(2) and log(3)/sqrt(3). The interval contains both activation points. At width one, the ramp at p is sinh(max(0,t-log p)).

The frozen declaration D5.S3.Zeros.GRH.riemannHypothesis puts every actual zero occurrence on the critical line. The existing width-one-half cosine identity therefore gives the arithmetic baseline K. Below log 4 the finite Mangoldt formula isolates the two ramps of width one half and a smooth function A.

With r=eta^2, the difference D of the two spectral traces has weights (1/4-r)/((r+gamma^2)*(1/4+gamma^2)). These weights, and their products with gamma and gamma squared, have summable majorants. Two differentiations give D''-rD=(r-1/4)K. At each prime the two widths have equal values and equal one-sided first and second derivatives at activation, so their ramp difference is C2. Subtracting these differences gives B''-rB=A''-A/4. Induction on derivative order gives smoothness throughout the interval.

The formula describes exact full-spectrum means after background calibration. A finite spectral cutoff or sampled instrument requires its own error estimates. The interval stops before the prime-square contribution at log 4.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth.actualTrace`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth.clippedRamp`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth.exists_background`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/ActualKernelGlobalStrictPositivity](../ActualKernelGlobalStrictPositivity.md)
- Dependency: [D5/S3/Zeros/GRH](../../../../Zeros/GRH.md)
