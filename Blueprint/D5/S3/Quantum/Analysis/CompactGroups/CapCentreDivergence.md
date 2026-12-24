# Divergence at the centre of a cap of the three-sphere

## Abstract

The partial sums of the character expansion of a cap of the three-sphere oscillate for ever at the centre of the cap.

Identify the three-sphere with the group SU(2), let θ be the angular distance from the identity, and let the cap of angular radius a be the set where θ < a. The angle has density (2/π) sin²θ for normalized Haar measure, and the irreducible character with index n is sin((n + 1)θ)/sin θ, with value n + 1 at the identity and (-1)ⁿ(n + 1) at the antipode. These facts motivate the two definitions below. They are not proved in the module, whose theorems concern the defined numbers.

**Definition 1.1 (Coefficients of the cap).**

$$\forall a \in \mathbb{R},\; \forall n \in \mathbb{N},\; \operatorname{capCoeff}\left(a, n\right) = \frac{2}{\pi} \int_{0}^{a} \operatorname{sin}\left(\theta\right) \operatorname{sin}\left((n+1) \theta\right) d\theta$$

*Formalization.* `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.capCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integral of the indicator of the cap against the character with index n. The factor sin θ in the denominator of the character cancels one of the two factors sin θ of the density.

**Definition 1.2 (The partial sum at the centre).**

$$\forall a \in \mathbb{R},\; \forall N \in \mathbb{N},\; \operatorname{centreSum}\left(a, N\right) = \sum_{0\le n\le N} (n+1) \operatorname{capCoeff}\left(a, n\right)$$

*Formalization.* `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.centreSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficients are weighted by the values n + 1 of the characters at the identity.

**Theorem 1.3 (The oscillation at the centre).**

$$\forall a \in \mathbb{R},\; ((0 < a) \land (a \le \pi)) \Rightarrow (\forall N \in \mathbb{N},\; \left|\operatorname{centreSum}\left(a, N\right)-(1-\frac{2}{\pi} \operatorname{cos}\left(\frac{a}{2}\right) \operatorname{sin}\left((N+\frac{3}{2}) a\right))\right| \le \frac{2+\frac{2}{\operatorname{sin}\left(\frac{a}{2}\right)}}{\pi (N+1)})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.centreSum_asymptotic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mark A. Pinsky and Michael E. Taylor (1997). *Pointwise Fourier inversion: a wave equation approach*. DOI: [10.1007/BF02648262](https://doi.org/10.1007/BF02648262). URL: <https://doi.org/10.1007/BF02648262>.

*Commentary.*

The value a = π is allowed. The cap is then the whole sphere up to one point, the factor cos(a/2) vanishes, and the partial sums equal 1. The radius of a cap is at most π, which is why the statement stops there. The hypothesis a > 0 is needed: for a = 0 every partial sum is 0 while the main term is 1. As a tends to 0 the amplitude (2/π) cos(a/2) tends to 2/π. The amplitude and the error term are derived here by direct computation; the full text of the cited article was not consulted.

Write s(k) for the integral of cos(kθ) from 0 to a, so that k s(k) = sin(ka) and s(0) = a. The product formula for sines gives π capCoeff(a, n) = s(n) - s(n + 2). After multiplication by n + 1 the sum over n telescopes, and π centreSum(a, N) = D(a) - 2 cos(a/2) sin((N + 3/2)a) - s(N + 1) + s(N + 2), where D(a) = a + 2 (s(1) + … + s(N + 1)) is π times the ordinary Fourier partial sum of an interval on the circle at its midpoint. Let m = N + 3/2. Then D(π) = π and the derivative of D is the Dirichlet kernel sin(mt)/sin(t/2). Add cos(mt)/(m sin(t/2)) to D(t). The derivative of the result is cos(mt) times the derivative of 1/(m sin(t/2)), and the latter function decreases on the interval from a to π. Since cos(mπ) = 0, this gives |D(a) - π| ≤ 2/(m sin(a/2)). The two remaining terms s(N + 1) and s(N + 2) are at most 1/(N + 1) in modulus.

**Theorem 1.4 (No limit at the centre).**

$$\forall a \in \mathbb{R},\; ((0 < a) \land (a < \pi)) \Rightarrow (\neg (\exists L \in \mathbb{R},\; \lim_{N\to \infty} \operatorname{centreSum}\left(a, N\right) = L))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.centreSum_not_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mark A. Pinsky and Michael E. Taylor (1997). *Pointwise Fourier inversion: a wave equation approach*. DOI: [10.1007/BF02648262](https://doi.org/10.1007/BF02648262). URL: <https://doi.org/10.1007/BF02648262>.

*Acknowledgement.* Michael Taylor (2001). *Eigenfunction expansions and the Pinsky phenomenon on compact manifolds*. DOI: [10.1007/BF02511223](https://doi.org/10.1007/BF02511223). URL: <https://doi.org/10.1007/BF02511223>.

*Commentary.*

This holds for every radius strictly between 0 and π. The upper bound is needed, because for a = π the partial sums are constant. The partial sums stay bounded, so the divergence is an oscillation. The effect is known as the Pinsky phenomenon. According to their abstracts, Pinsky and Taylor study pointwise convergence and divergence of such expansions on spheres, among other spaces, and Taylor treats the phenomenon for functions with a jump across the boundary of a ball on compact manifolds of dimension three. Only the abstracts were read. They do not state this theorem for caps, so it is recorded as derived here, without a claim of novelty.

Suppose the partial sums converge. Since cos(a/2) is not zero, the asymptotic formula shows that v(N) = sin((N + 3/2)a) converges to some number l. The recurrence v(N + 2) + v(N) = 2 cos(a) v(N + 1) gives l (1 - cos a) = 0, so l = 0. The addition formula v(N + 1) = v(N) cos a + cos((N + 3/2)a) sin a then shows that cos((N + 3/2)a) also tends to 0. This contradicts sin² + cos² = 1.

**Theorem 1.5 (The antipode).**

$$\forall a \in \mathbb{R},\; \forall N \in \mathbb{N},\; \sum_{0\le n\le N} (-1)^{n} (n+1) \operatorname{capCoeff}\left(a, n\right) = 1-\operatorname{centreSum}\left(\pi-a, N\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.antipodeSum_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mark A. Pinsky and Michael E. Taylor (1997). *Pointwise Fourier inversion: a wave equation approach*. DOI: [10.1007/BF02648262](https://doi.org/10.1007/BF02648262). URL: <https://doi.org/10.1007/BF02648262>.

*Commentary.*

The left-hand side is the partial sum at the antipode, where the character with index n equals (-1)ⁿ(n + 1). For 0 < a < π the complementary radius π - a lies in the same range. The identity and the preceding theorem therefore show by hand that the partial sums at the antipode do not converge either.

For k ≥ 1 the relation sin(k(π - a)) = -(-1)ᵏ sin(ka) turns s(k) at π - a into -(-1)ᵏ s(k) at a, while s(0) becomes π - a. Hence (-1)ⁿ capCoeff(a, n) + capCoeff(π - a, n) is 1 for n = 0 and 0 for n ≥ 1. Multiply by n + 1 and sum.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.antipodeSum_eq`
- Truth anchor: `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.capCoeff`
- Truth anchor: `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.centreSum`
- Truth anchor: `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.centreSum_asymptotic`
- Truth anchor: `D5/S3/Quantum/Analysis/CompactGroups/CapCentreDivergence.centreSum_not_tendsto`
