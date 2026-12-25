# Phase of a Latitude Polygon

## Abstract

The phase of a regular polygon on a circle of latitude is monotone in the number of vertices, and its distance to the phase of the circle is an explicit integral.

**Definition 1.1 (Phase of one step).**

$$\operatorname{stepPhase}\left(t, x\right)=\operatorname{arg}\left(1-t+t e^{ix}\right)$$

*Formalization.* `D5/S3/Quantum/PureState/LatitudePolygonPhase.stepPhase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix t between 0 and 1. The unit vectors with amplitudes √(1−t) and √t·e^(iφ) form a circle of latitude on the Bloch sphere, and 1−t+t·e^(ix) is the inner product of two of them whose azimuths differ by x. The argument is the principal one, with values in (−π, π].

**Definition 1.2 (Phase of the regular polygon).**

$$\operatorname{polygonPhase}\left(t, N\right)=N \operatorname{stepPhase}\left(t, \frac{2\pi}{N}\right)$$

*Formalization.* `D5/S3/Quantum/PureState/LatitudePolygonPhase.polygonPhase` (`✓ std3`).

*Citation.* P. Facchi, A. G. Klein, S. Pascazio, L. S. Schulman (1999). *Berry phase from a quantum Zeno effect*. DOI: [10.1016/S0375-9601(99)00323-0](https://doi.org/10.1016/S0375-9601(99)00323-0). URL: <https://doi.org/10.1016/S0375-9601(99)00323-0>.

*Commentary.*

For an integer N this is the sum of the N equal step phases of the regular N-gon on the circle. The definition makes sense for every real N.

With cos Θ = 1−2t this is the phase π − N·arctan(cos Θ·tan(π/N)) that Facchi, Klein, Pascazio and Schulman (Phys. Lett. A 257 (1999) 232, eqs. (2.8) and (2.11)) compute for N projections around a circle of latitude; twice this number is the solid angle of the regular N-gon with geodesic sides. The inner product of two latitude vectors is computed in Lean as `D5/S3/Quantum/Information/BargmannImaginaryMaximizers.latitude_dot`.

**Theorem 1.3 (Exact defect from the phase of the circle).**

$$\begin{aligned}\forall t, N \in \mathbb{R}, 2 \le N \land \neg(t=\frac{1}{2} \land N=2) \Rightarrow\\2\pi t-\operatorname{polygonPhase}\left(t, N\right)=N t(1-t)(1-2t)\int_{0}^{2\pi/N}\frac{1-\operatorname{cos}\left(u\right)}{1-2t(1-t)(1-\operatorname{cos}\left(u\right))}\,du\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/LatitudePolygonPhase.polygonPhase_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity holds for every real t; the values 0 ≤ t ≤ 1 are the ones that describe states. The case t = 1/2 and N = 2 is excluded because the inner product of consecutive vectors is then 0. Everywhere else on the stated range the denominator, which is the squared modulus of 1−t+t·e^(iu), is positive on the interval of integration.

For 0 < u < π the overlap is not real when t ≠ 0 and equals 1 when t = 0, so it avoids the negative real axis and its argument is differentiable. Along the arc its derivative is t minus t(1−t)(1−2t) times the integrand. The argument is also continuous at the ends of the arc. At u = π with t > 1/2 the overlap reaches the negative real axis from above, the side on which the principal argument is continuous. The fundamental theorem of calculus on [0, 2π/N] and multiplication by N give the identity.

**Theorem 1.4 (Monotonicity trichotomy).**

$$\begin{aligned}\forall t \in \mathbb{R}, 0 < t < 1 \Rightarrow\\(t < \frac{1}{2} \Rightarrow \forall M, N, 2 \le M < N \Rightarrow \operatorname{polygonPhase}\left(t, M\right) < \operatorname{polygonPhase}\left(t, N\right)) \land\\(t=\frac{1}{2} \Rightarrow \forall N, 2 < N \Rightarrow \operatorname{polygonPhase}\left(t, N\right)=\pi) \land\\(\frac{1}{2} < t \Rightarrow \forall M, N, 2 \le M < N \Rightarrow \operatorname{polygonPhase}\left(t, N\right) < \operatorname{polygonPhase}\left(t, M\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/LatitudePolygonPhase.polygonPhase_trichotomy` (`✓ std3`). ∎

*Citation.* Aladár Heppes (1967). *On the Number of Spheres Which can Hide a Given Sphere*. DOI: [10.4153/CJM-1967-033-4](https://doi.org/10.4153/CJM-1967-033-4). URL: <https://doi.org/10.4153/CJM-1967-033-4>.

*Commentary.*

M and N range over real numbers. For t = 1/2 the value N = 2 is excluded for the reason given above.

Rescaling the integral in the defect identity to the unit interval turns N times the integral over [0, 2π/N] into 2π times the integral over s in [0, 1] of the integrand at 2πs/N. The integrand is strictly increasing on [0, π], so this quantity strictly decreases as N grows. The sign of 1−2t then decides the direction in which the polygon phase moves, and for t = 1/2 the defect is 0.

The monotonicity is known. Heppes (Canad. J. Math. 19 (1967) 413, p. 414), outlining a method of L. Fejes Tóth, states without proof that the area 2π − 2k·arctan(cos r·tan(π/k)) of the regular k-gon inscribed in a spherical cap of radius r is a concave monotone function of k. With cos r = 1−2t this area is twice the polygon phase, which gives the case t < 1/2; the case t > 1/2 follows by exchanging t and 1−t. The proof here is an independent one through the integral identity. In the sources consulted the integral form of the defect was not found; no priority is claimed for it.

## References

- Truth anchor: `D5/S3/Quantum/Information/BargmannImaginaryMaximizers.latitude_dot`
- Truth anchor: `D5/S3/Quantum/PureState/LatitudePolygonPhase.polygonPhase`
- Truth anchor: `D5/S3/Quantum/PureState/LatitudePolygonPhase.polygonPhase_defect`
- Truth anchor: `D5/S3/Quantum/PureState/LatitudePolygonPhase.polygonPhase_trichotomy`
- Truth anchor: `D5/S3/Quantum/PureState/LatitudePolygonPhase.stepPhase`
