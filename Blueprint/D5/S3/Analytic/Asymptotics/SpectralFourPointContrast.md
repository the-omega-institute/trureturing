# Four-point contrast for bounded spectral loss

## Abstract

Four equally spaced samples distinguish bounded spectral and exponential losses.

**Theorem 1.1 (Four equally spaced samples give opposite contrast signs).**

Lean statement: `D5/S3/Analytic/Asymptotics/SpectralFourPointContrast.spectral_four_point_contrast`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/SpectralFourPointContrast.spectral_four_point_contrast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take u≥0 and d>0 with u+3d≤π. Write M=u+3d/2, m=2 sin(d/8) min(sin(M/4),sin(M)), κ=m/2, C=π(u+d/2)/(2d) and ε=κ/(4C). Both κ and ε are positive. With Δ the forward difference of step d, define T(f)=Δ³f(u)−κΔ²f(u)+εΔf(u). For |β|≤1, the contrast of 1−cos(βx) is nonpositive and is strictly negative if β is nonzero.

The contrast is nonpositive on any finite nonnegative mixture of these cosine losses after adding a fixed real offset and multiplying the mixture by a nonnegative gain. If the mixture weights sum to one, the same bound holds for the affine readout of the survival probability loss 1−[(∑ᵢ w(i)cos(xv(i)/2))²+(∑ᵢ w(i)sin(xv(i)/2))²], where |v(i)|≤1. The four probability samples occur at half the displayed phase times.

For f(x)=b+g(1−exp(−a(x−u))), with a>0, g>0 and real b, put h=1−exp(−ad). Then T(f)=g h(h²+κh+ε)≥g h ε>0. Here g is the amplitude of the exponential loss measured from the first sample.

For β>0, put S=sin(βd/2). The cosine identities give Δf(u)=2S sin(β(u+d/2)), Δ²f(u)=4S² cos(β(u+d)) and Δ³f(u)=−8S³ sin(βM) for f(x)=1−cos(βx). If β≤1/4, then cos(β(u+d))≥1/2. If β≥1/4, sine concavity bounds sin(βM) below by min(sin(M/4),sin(M)), and monotonicity gives S≥sin(d/8). In either case Δ³f(u)−κΔ²f(u)≤−4S²κ/2. The inequality sin(z)≥2z/π on [0,π/2] yields Δf(u)≤4S²C, so the full contrast is at most −S²κ. Cosine is even, giving the same bound for negative frequencies.

Linearity gives the finite mixture and cancels every fixed offset. The probability autocorrelation formula uses pair weights w(i)w(j) and frequencies (v(i)−v(j))/2 in [−1,1]. The exponential formula follows by expanding the three differences of exp(−a(x−u)).

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/SpectralFourPointContrast.spectral_four_point_contrast`
- Dependency: [D5/S3/Analytic/Asymptotics/SpectralProbabilityMinimax](SpectralProbabilityMinimax.md)
