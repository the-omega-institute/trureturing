# Inverting a quaternion rotation on a coordinate plane

## Abstract

Write a real unit quaternion as q=a+bi+cj+dk and put z=a+bi, w=c+di in the complex plane. The four signed entries of B are the j and k components of qj conjugate(q) and qk conjugate(q), taken as its two columns. Let Z=((Bjj+Bkk)+i(Bkj−Bjk))/2 and W=((Bjj−Bkk)+i(Bkj+Bjk))/2. For two spins let d be their shortest chord after independent signs on their two complex coordinates. Write h=d² and E=‖B−B′‖² for the squared Frobenius discrepancy. Let m≥0 be a common lower bound on the four component moduli when applying the interior estimate. For 0≤h≤2 define U(h)=2h(4−h). Define L(h)=2h² for h≤1 and L(h)=4−2(2−h)² for h≥1.

**Theorem 1.1 (The two complex squares determine the fibre and sharp stability).**

$$\begin{aligned}(Z,W)&=(z^2,w^2),\quad |Z|+|W|=1,\\L(h)&\leq E\leq U(h),\quad 0\leq h\leq2,\\E&\geq 4m^2h\quad (|z|,|w|,|z'|,|w'|\geq m)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PairedComplexSquareInverse.plane_block_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A block is reachable exactly when |Z|+|W|=1. Each choice of complex square roots yields a unit spin in its fibre. The signs of z and w are independent, giving four spins when both are nonzero and two on either coordinate circle. Simultaneous negation and quaternion conjugation by i generate these sign changes.

Both error bounds L(h) and U(h) are attained at every h between 0 and 2. In particular d²≤√E≤2√2 d. The first constant is attained for two spins on different coordinate circles, where h=2 and E=4. The forward factor approaches 2√2 along the upper envelope as h decreases to zero. With ℓ and H denoting the smaller and larger of |z−z′|² and |z+z′|² in each component, E is twice the sum of the two products ℓH. The four squared chords sum to 4. Ordering the two smaller chords gives the change in the lower envelope at h=1.

If each component of both spins has modulus at least m>0, then d≤√E/(2m). For any 0<m≤1/√2, keep z=√(1−m²) and change w from m to im. This gives h=2m² and E=8m⁴, attaining the interior constant. As m decreases to zero these same spins rule out every global inverse Hölder exponent greater than 1/2, at any finite positive constant.

Changing readout axes by a known real orthogonal frame preserves the Frobenius norm. A further real gain g multiplies the squared discrepancy by g². In the four-address experiment the reported gain is 76/181. The block analyzed here is the calibrated input. The address calibration and the inverse experiment are described at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7326781850.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PairedComplexSquareInverse.plane_block_law`
