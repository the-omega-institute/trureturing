# Monitored return at a fixed eigenphase gap

## Abstract

Two eigenvector slots give exact monitored returns and sharp deadlines.

Let U be a unitary on a complete complex Hilbert space. Fix orthonormal vectors e and f with Ue = lambda e and Uf = mu f. The eigenvalues may coincide. Use the actual frozen monitored return protocol, which tests the line through the unit preparation v after each unitary step. Write S(v,n) for its survival probability and P(v,n) for its first-return probability at positive probe n, with U fixed.

A preparation has v = x e + y f with complex amplitudes and squared moduli summing to one. The weight p is the squared modulus of x, g is the squared norm of lambda minus mu divided by four, and r = 4p(1-p)g is the first-miss probability.

**Theorem 1.1 (Exact survival and first-return laws).**

$$\left(\forall k \in \mathbb{N},\; \operatorname{S}\left(v, k+1\right) = r (1-r)^{k}\right) \land \left(\operatorname{P}\left(v, 1\right) = 1-r \land \left(\forall k \in \mathbb{N},\; \operatorname{P}\left(v, k+2\right) = r^{2} (1-r)^{k}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredTwoPhaseDeadline.two_phase_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ruoyu Yin, Klaus Ziegler, Felix Thiel, Eli Barkai (2019). *Large fluctuations of the first detected quantum return time*. DOI: [10.1103/PhysRevResearch.1.033086](https://doi.org/10.1103/PhysRevResearch.1.033086). URL: <https://arxiv.org/html/1903.03394v4#S2.SS2>.

*Acknowledgement.* Qingyuan Wang, Silin Ren, Ruoyu Yin, Klaus Ziegler, Eli Barkai, Sabine Tornow (2024). *First Hitting Times on a Quantum Computer: Tracking vs. Local Monitoring, Topological Effects, and Dark States*. DOI: [10.3390/e26100869](https://doi.org/10.3390/e26100869). URL: <https://doi.org/10.3390/e26100869>.

*Commentary.*

Within the invariant plane, w = -conj(y)e + conj(x)f is unit and orthogonal to v. Subtracting the singleton projection sends Uv and Uw to multiples of w, with coefficients xy(mu-lambda) and conj(y)y lambda + conj(x)x mu. The first coefficient has squared modulus r. The squared projection of Uw onto v is also r, so the second coefficient has squared modulus 1-r by the orthogonal norm split. Induction on the actual monitored history gives the survival law. Frozen monitored conservation then gives both first-return formulas by differences.

At r = 0 return is certain at probe one. At r = 1 the first return is certain at probe two. Yin et al., Section II B, Equations (8)–(11), give the same positive-gap law by specializing to two occupied phases and expanding the generating function. Wang et al., published Section 7.1.1, Equation (11), give its geometric structure for the effective two-level zero-flux on-site model.

**Theorem 1.2 (Sharp fixed-gap survival and all equality weights).**

$$\left(\forall x \in \mathbb{C},\; \forall y \in \mathbb{C},\; \left\lVert x \right\rVert^{2}+\left\lVert y \right\rVert^{2} = 1 \Rightarrow \left(\operatorname{S}\left(v, N\right)\le B \land \left(\left(\operatorname{S}\left(v, N\right) = B \Leftrightarrow r = r_{*}\right) \land \left(0<g \Rightarrow \left(\operatorname{S}\left(v, N\right) = B \Leftrightarrow \left(p = \frac{1-\sqrt{1-\frac{r_{*}}{g}}}{2} \lor p = \frac{1+\sqrt{1-\frac{r_{*}}{g}}}{2}\right)\right)\right)\right)\right)\right) \land \left(\exists x \in \mathbb{C},\; \exists y \in \mathbb{C},\; \left\lVert x \right\rVert^{2}+\left\lVert y \right\rVert^{2} = 1 \land \left(\left\lVert v \right\rVert = 1 \land \operatorname{S}\left(v, N\right) = B\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredTwoPhaseDeadline.sharp_deadline` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the same U, e and f and any natural deadline N at least one. Put rStar = min(g, 1/N) and B = rStar(1-rStar)^(N-1). The bound and both equality statements apply to every normalized pair of amplitudes. The existential clause asserts a unit preparation made from the same pair which attains B.

The chord bound gives 0 <= g <= 1 and weight normalization gives 0 <= r <= g. For N = 1 the objective is linear. For N at least two its derivative in the interior is (1-r)^(N-2) times (1-Nr). Strict monotonicity on the closed intervals on either side of 1/N, including their endpoints, makes rStar the unique optimal miss probability.

Every miss probability in the closed interval from zero to g is attainable. For g > 0 the equality weights solve the quadratic shown above. They coalesce at p = 1/2 when g <= 1/N and give two symmetric weights when g > 1/N. Real square root amplitudes for p and 1-p give unit preparations with the desired weight. Relative phase is unrestricted. At g = 0 all normalized preparations tie with zero survival.

**Theorem 1.3 (Expected excess probes).**

$$\operatorname{HasSum}\left((n:\mathbb{N})\mapsto \operatorname{S}\left(v, N+n\right), X\right) \land \left(\operatorname{HasSum}\left((n:\mathbb{N})\mapsto (n+1)\cdot\operatorname{P}\left(v, N+n+1\right), X\right) \land \left(\forall xPrime \in \mathbb{C},\; \forall yPrime \in \mathbb{C},\; \left\lVert xPrime \right\rVert^{2}+\left\lVert yPrime \right\rVert^{2} = 1 \Rightarrow (\operatorname{let} vPrime = xPrime e+yPrime f, rPrime = 4 \left\lVert xPrime \right\rVert^{2} (1-\left\lVert xPrime \right\rVert^{2}) g, \left(2\le N \land \left(0<r \land r<rPrime\right)\right) \Rightarrow \sum_{n=0}^{\infty} \operatorname{S}\left(vPrime, N+n\right)<X)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredTwoPhaseDeadline.excess_probes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* F. Alberto Grunbaum, Luis Velazquez, Albert H. Werner, Reinhard F. Werner (2013). *Recurrence for discrete time unitary evolutions*. URL: <https://arxiv.org/abs/1202.3903v3>.

*Commentary.*

For a natural deadline N at least one, X is zero at r = 0 and equals (1-r)^(N-1) for positive r. The two convergent series give the same X. In the weighted first-return series, a return at N+n+1 contributes n+1 excess probes and a return at or before N contributes zero. The ordinary geometric sum and its version weighted by n+1 give the two formulas directly.

For every other normalized preparation vPrime from the same pair, let rPrime be its first-miss probability. When N is at least two and 0 < r < rPrime, the tail sum for vPrime is strictly smaller than X. At N = 1 every positive miss gives X = 1. At any positive deadline the zero-miss preparation gives X = 0. The finite-resolution conditional mean in Wang et al., Equation (12), instead averages return times detected by the cutoff.

In section 7.3 of Quantum Geometry, the example First-Return Statistics of a Rotating Qubit (ex-first-return-qubit) uses a Bloch step delta about the X axis and the initial coordinate vector. The two X-eigenvectors have equal weights and eigenphases with arguments plus and minus delta/2, giving g = r = sin(delta/2)^2. This is the equal-weight rotation of Grunbaum et al., Example 2, Equation (48), with their rotation parameter equal to delta/2 in the phase pair. Their Theorem 2 gives mean two for two distinct occupied phases. Here the first-return law and the N = 1 excess also give mean two for r > 0 and mean one at r = 0.

At the fixed gap g = 1, unit square root preparations with weights (1-sqrt(4/5))/2 and (1-sqrt(1/5))/2 yield r = 1/5 and r = 4/5 respectively. Their first-probe survival probabilities are 1/5 and 4/5, both second-probe probabilities are 4/25, and their third-probe probabilities are 16/125 and 4/125. The deadline ranking reverses while the mean is two for both.

## References

- Truth anchor: `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredTwoPhaseDeadline.excess_probes`
- Truth anchor: `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredTwoPhaseDeadline.sharp_deadline`
- Truth anchor: `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredTwoPhaseDeadline.two_phase_law`
- Dependency: [D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredReturnConservation](MonitoredReturnConservation.md)
- Narrative reference: [D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredReturnConservation](MonitoredReturnConservation.md)
