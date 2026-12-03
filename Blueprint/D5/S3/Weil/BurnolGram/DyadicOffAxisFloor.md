# A Real-Coordinate Dyadic Transform Floor

## Abstract

The native dyadic density has a quantitative transform floor with a cutoff depending only on the real coordinate of the complex frequency.

**Theorem 1.1 (The exact pole factor and a quadratic tail).**

$$\forall R \in \operatorname{Real}\left(\right),\; 0 < R \Rightarrow \left(\forall z \in \operatorname{Complex}\left(\right), J \in \operatorname{Natural}\left(\right),\; \operatorname{max}\left(0, 1 - \frac{\left(R \cdot \operatorname{re}\left(z\right)\right)^{2}}{18 \cdot 4^{J}}\right) \cdot \operatorname{norm}\left(z^{2} + \frac{1}{4}\right) \cdot \operatorname{H}\left(R, z, J\right) \le \operatorname{norm}\left(\left(z^{2} + \frac{1}{4}\right) \cdot \operatorname{densityFourierLaplace}\left(\operatorname{dyadicConvolutionDensity}\left(2 \cdot R\right), z\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/BurnolGram/DyadicOffAxisFloor.pole_multiplied_dyadic_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write z=x+iy and let Phi_R be the Fourier-Laplace transform, with kernel exp(i z t), of dyadicConvolutionDensity(2R). Its half-widths are R/2, R/4, R/8 and so on, and its transform is the convergent product of sinc(R z/2^j), starting at j=1. The removable value of each sinc at zero is one. Write H(R,z,J) for the product of the norms of the first J factors, namely sinc(R z/2^(j+1)) for j from zero through J-1; the empty product is one. The condition R>0 makes every interval half-width positive and supplies the normalized density and its native product-transform identity; zero width is outside that probability-density construction.

The identity norm(sin(x+iy))^2=sin(x)^2+sinh(y)^2 and abs(sinh(y))>=abs(y) give two factor estimates. The complex sinc norm dominates abs(sinc(x)). Retain the first J factors exactly as H(R,z,J). The same sine identity shows that each positive scaling of z has sinc norm at least abs(y)/norm(z), so H also dominates the Jth power of that ratio. For this ancillary estimate set the ratio to zero at z=0, and take its zeroth power to be one.

For the tail, sinc(t)>=1-t^2/6 on the real axis. The sum of its dyadic quadratic deficits after the first J factors is exactly (R x)^2/(18 times 4^J). A finite product of one minus nonnegative deficits is at least one minus their sum when that sum is at most one. Apply this estimate when the total deficit is at most one; otherwise use the zero lower bound. This gives the positive part of the quadratic bracket. Pass the finite lower bound to the native product limit and multiply by the exact norm of z^2+1/4.

If R times abs(Re z) is at most 2^J, the quadratic bracket is at least 17/18. This condition places no upper bound on abs(Im z). The inequality includes the origin and J=0. The exact head also retains information on the real axis where the ratio bound vanishes for J>0. When the bracket is positive, the lower bound is positive for a nonreal frequency away from plus or minus i/2. The factor norm(z^2+1/4) must be retained on the imaginary axis.

This is an analytic estimate for the multiplied transform. A time-side pole-killed Weil test requires its own derivative, support and Fourier identities. The estimate establishes no Gram positivity. Applications to complete spectral sums must preserve analytic multiplicities, supply the multiplicity-weighted fourth-moment envelope Summable(n maps to m_n/(1+(Re gamma_n)^2)^2) explicitly, prove summability of each series before subtraction, and distinguish ordinary complex squares from squared norms.

## References

- Truth anchor: `D5/S3/Weil/BurnolGram/DyadicOffAxisFloor.pole_multiplied_dyadic_floor`
- Dependency: [D5/S3/Fourier/DyadicConvolutionDensity](../../Fourier/DyadicConvolutionDensity.md)
