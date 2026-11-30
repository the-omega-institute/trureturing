# Joint Affine Envelope Energy

## Abstract

A common positive weight controls affine endpoint and derivative energy in every real inner product space.

**Theorem 1.1 (A dimension-independent bound for the same two vectors).**

$$\forall E: Type, [NormedAddCommGroup E] [InnerProductSpace \mathbb{R} E], \forall u, b\in E, \Vert u-\frac{1}{2}b\Vert^{2}+\Vert u+\frac{1}{2}b\Vert^{2}+2\Vert b\Vert\int_{-\frac{1}{2}}^{\frac{1}{2}} \Vert u+yb\Vert dy\le (12+\frac{1}{1800})(\Vert u\Vert^{2}+\frac{\Vert b\Vert^{2}}{12})$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Repulsion/AffineEnvelope.affine_envelope_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vectors u and b belong to one real inner product space E; completeness is not required. The integral uses Lebesgue measure. Its affine path is u+y*b, centered on the interval [-1/2,1/2]. The right side uses the diagonal energy |u|^2+|b|^2/12 of this same path.

For d>0 choose w(y)=sqrt(y^2+d+d^2), which is positive everywhere. Writing A=|u|^2, B=|b|^2 and c=<u,b>, the function A*log(y+w(y))+(B*y+2*c)*w(y) has derivative |u+y*b|^2/w(y)+B*w(y). The square (|u+y*b|-|b|*w(y))^2 is nonnegative, so this derivative dominates 2*|b|*|u+y*b|.

At both endpoints w=1/2+d, and the two logarithm arguments are d and 1+d. The mixed endpoint terms cancel. Integrating the derivative therefore bounds the integral contribution by log((1+d)/d)*A+(1/2+d)*B. Set d=1/21600. The exponential-series bound exp(2)>=155/21 implies exp(10)>21601 and hence log(21601)<10. Adding the endpoint squares gives the displayed estimate.

No division by a vector norm or by the diagonal energy occurs. The bound covers zero vectors and zero-dimensional spaces. It supplies the envelope energy step for confluent Gram estimates; it establishes no zero-spacing or simplicity assertion for the Riemann zeta function.

## References

- Truth anchor: `D5/S3/Zeros/Repulsion/AffineEnvelope.affine_envelope_le`
