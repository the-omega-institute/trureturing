# Three-time contrast with an unknown affine readout

## Abstract

Affine readouts admit a sharp three-time survival-loss separation.

**Theorem 1.1 (Rate-independent sign separation and sharp three-sample error).**

Lean statement: `D5/S3/Analytic/Asymptotics/SpectralAffineContrast.spectral_affine_contrast`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/SpectralAffineContrast.spectral_affine_contrast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let w(i) be nonnegative weights summing to one on a finite index type, and let |v(i)| ≤ 1. Define the probability loss L(x)=1−[(∑ᵢ w(i)cos(xv(i)))²+(∑ᵢ w(i)sin(xv(i)))²], D(x)=1−cos(2x) and the exponential loss A(x)=1−exp(−ax), a>0. Choose 0<s<t≤π/2 with c=D(s)/D(t)<r=s/t. For arbitrary real offsets bC,bM and gains gC≥0,gM>0, set fC(x)=bC+gC L(x), fM(x)=bM+gM A(x). Write Cρ(f)=f(s)−ρf(t)−(1−ρ)f(0) and G=gM(A(s)−c A(t)).

Then G≥gM(r−c)A(t)>0. For every c≤ρ<r, one has Cρ(fC)≤0 and Cρ(fM)≥gM(r−ρ)A(t), with Cρ(fM)>0. If |fM(x)−fC(x)|≤ε at all three sample times x=0,s,t, then G≤2ε.

Assume additionally gC>0 and gM A(t)≤gC D(t)/2. There exist two frequencies in [−1,1] with nonnegative weights summing to one and associated probability loss Ledge such that the affine readout fEdge(x)=bM+G/2+gC Ledge(x) has differences fM(0)−fEdge(0)=−G/2, fM(s)−fEdge(s)=G/2, and fM(t)−fEdge(t)=−G/2. If bM+G/2≥0 and bM+G/2+gC≤1, fEdge lies in [0,1] at every real x.

The ordered survival-probability ratio yields L(s)≤c L(t). Convexity of the exponential, applied to −at and zero with weights r and 1−r, gives A(s)≥r A(t)>0. Both losses vanish at zero and the three contrast coefficients sum to zero, so either unknown offset cancels. At ρ=c, the difference between the two contrasts is at least G. Since 0≤c≤1, a difference of at most ε at each of the three samples can change the contrast by at most 2ε.

For sharpness, set k=gM A(t)/(gC D(t)) in [0,1/2] and use the two-frequency realization of the probability loss kD(x). The closed readout then matches the Markov change from zero to t. The chosen offset centers the three residuals at ±G/2. Physical probability readouts also require a nonnegative offset and offset plus gain at most one. The stated additional conditions guarantee these bounds for the constructed readout.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/SpectralAffineContrast.spectral_affine_contrast`
- Dependency: [D5/S3/Analytic/Asymptotics/SpectralProbabilityMinimax](SpectralProbabilityMinimax.md)
