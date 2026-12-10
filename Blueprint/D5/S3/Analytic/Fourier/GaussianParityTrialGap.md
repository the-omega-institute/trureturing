# Parity trial values at a sinc zero

## Abstract

The signed difference of the even and odd trial values has an all-offset cubic error bound.

**Theorem 1.1 (Finite cubic remainder on the unit window).**

$$\left|2 \cdot (Ie^{2}-Io^{2})-\operatorname{cos}\left(2 \cdot b\right) \cdot (\frac{u}{b}-\frac{u^{2}}{2 \cdot b^{2}})\right| \le (\frac{2}{3 \cdot b} + \frac{7}{2 \cdot b^{3}}) \cdot \left|u\right|^{3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/GaussianParityTrialGap.abs_trial_gap_sub_quadratic_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take b > 0 with sin(2b) = 0 and any real offset u. Write Ie and Io for the means of cos(bx) cos((b+u)x) and sin(bx) sin((b+u)x), respectively, with measure dx/2 on [−1,1]. The corresponding trial values are twice their squares.

The centered cosine-product integral gives Ie after normalization. For Io, apply product-to-sum and the normalized cosine mean. This gives Ie = (sinc(u) + sinc(2b+u))/2 and Io = (sinc(u) − sinc(2b+u))/2. Thus the signed trial gap is 2 sinc(u) sinc(2b+u), with sinc(0) = 1.

When |u| ≤ b, the positive denominator 2b+u is at least b. Sine addition and the identity sin(u) = u sinc(u) give the gap as 2 cos(2b) u sinc(u)²/(2b+u), including at u = 0. The quadratic lower bound 1 − u²/6 ≤ sinc(u) from DyadicOffAxisFloor.real_sinc_lower and the bound |sinc(u)| ≤ 1 give |sinc(u)²−1| ≤ u²/3. Replacing sinc(u)² by one costs at most 2|u|³/(3b). The remaining rational error has magnitude |u|³/(2b²(2b+u)), at most |u|³/(2b³).

When |u| > b, the exact gap has magnitude at most two. Writing r = |u|/b, the total error is at most 2 + r + r²/2 ≤ 7r³/2. This estimate applies also at u = −2b, where the sinc factor takes its defined value.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/GaussianParityTrialGap.abs_trial_gap_sub_quadratic_le`
- Dependency: [D5/S3/Fourier/Concentration/FiniteSincCollisionMoment](../../Fourier/Concentration/FiniteSincCollisionMoment.md)
- Dependency: [D5/S3/Weil/BurnolGram/DyadicOffAxisFloor](../../Weil/BurnolGram/DyadicOffAxisFloor.md)
- Dependency: [D5/S3/Weil/ZetaBridge/PhysicalCompressedCosineMatrix](../../Weil/ZetaBridge/PhysicalCompressedCosineMatrix.md)
