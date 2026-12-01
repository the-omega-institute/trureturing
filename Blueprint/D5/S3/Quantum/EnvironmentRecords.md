# Environment Records and Selected Fixed Entries

## Abstract

Tracing controlled qubit records gives phase damping under the stated Gram condition, and unit overlaps characterize the record-channel fixed points.

Let r be a function from Fin(2) to Fin(2) to the complex numbers, and let rho be an arbitrary complex two-by-two matrix. The record overlap G is the sum of r(i,a) times the complex conjugate of r(j,a), over the two environment indices a. The controlled joint matrix has entry r(i,a) times the conjugate of r(j,b) times rho(i,j) at indices (i,a),(j,b). The environment trace sums the entries at (i,a),(j,a).

In the odd-prime Hadamard-convolution coupling of Luo and Xiong, a paper result characterizes when the second output can simulate the first. For a pure environment, a completely positive trace-preserving simulator exists exactly when the environment is a Weyl translate of a parity eigenstate. Weyl averaging and equality of the two output multipliers' moduli force a single displacement to implement the simulation. The same test applies to the weak complementary output of a mixed environment.

When the observer also retains a purification of the environment, the mixed criterion is the convex hull of the pure displaced-parity states. A symmetric Choi extension decomposes into positive blocks that each commute with a displaced parity. For a qutrit environment diagonal with three distinct weights, the coupling output and the purification label together determine the input basis label and permit exact simulation. The second output alone fails the displaced-parity test. This result assumes the specified coupling and is documented with its proof in the Luo and Xiong Library entry.

A two-interval Gaussian interaction gives an operational test for memory across a system reset. Assume a fixed Gaussian environment initially in product with the system. Let C transfer the initial system into the environment in the first interval and F transfer the environment back in the second. The final state after an outcome-discarded reset depends on the initial preparation exactly when FC is nonzero. Even when FC vanishes, the covariance between a pre-reset system quadrature and the accessible environment quadrature can preserve dependence on a retained measurement outcome.

The paper proof gives both matrix tests and shows that for one environment mode the process factors across the cut precisely when one interval has zero environment-to-system block. Two smooth quadratic models have identical CP-divisible one-time channels and different reset responses. The result uses interventions and full symplectic propagators as in the Banerjee et al. Library entry.

A finite environment can select one unitary that preserves the reset state and use it at every link. Independent resampling from the same ensemble gives the same joint probabilities when intermediate operations measure and prepare that reset state. The phase-flip example has a two-state environment and a relative-entropy gap of n minus one bits from the nearest Markov product on n qubit links.

For mixtures of reset-preserving unitary links, the joint commutant of a reset menu gives the sharp rate of this gap. A finite Fourier ensemble attains the rate and gives every finite-horizon Choi spectrum by circular convolution. The Kaur et al. Library entry states the proof and specifies the records needed for a conditional erasure comparison.

For a pure qubit reset, allowing nonunitary conditional channels raises the sharp hidden rate to one half of log base two of five bits per link. A three-state environment selects identity, phase flip or the pure replacement channel. The Kaur et al. Library entry gives the arbitrary-dimensional bound for latent mixtures of product channels.

**Theorem 1.1 (A prescribed record Gram matrix yields phase damping).**

$$\forall r:\operatorname{Fin}\left(2\right)\to\operatorname{Fin}\left(2\right)\to\mathbb{C},\ \forall \rho \in \operatorname{Matrix}\left(\operatorname{Fin}\left(2\right), \operatorname{Fin}\left(2\right), \mathbb{C}\right),\ \forall c \in [0,1],\ (\forall i, j \in \operatorname{Fin}\left(2\right),\ \operatorname{recordOverlap}\left(r, i, j\right) = \operatorname{if}\left(i = j, 1, c\right)) \Rightarrow \operatorname{traceEnvironment}\left(\operatorname{controlledRecordJointState}\left(r, \rho\right)\right) = \operatorname{phaseDamping}\left(c, \rho\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/EnvironmentRecords.trace_environment_controlled_record_eq_phase_damping` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wojciech H. Zurek (2003). *Decoherence, einselection, and the quantum origins of the classical*. DOI: [10.1103/RevModPhys.75.715](https://doi.org/10.1103/RevModPhys.75.715).

*Commentary.*

Let c be a DampingCoefficient, so its real value lies in [0,1]. Suppose, for every i and j in Fin(2), that G(i,j) equals one when i = j and the complex cast of c otherwise. Then tracing the environment out of controlledRecordJointState(r,rho) equals phaseDamping(c,rho). The Gram premise includes unit norm for each record. No positivity, Hermiticity, or trace-one condition is imposed on rho.

Entrywise, the finite environment sum factors as G(i,j) times rho(i,j). Substitution of the Gram premise preserves diagonal entries and multiplies every off-diagonal entry by c. Zurek's review supplies the environment-overlap interpretation; this identity is derived from the explicitly defined finite record interaction and assumes the stated overlaps.

**Theorem 1.2 (Unit record overlaps select the fixed entries).**

$$\forall r:\operatorname{Fin}\left(2\right)\to\operatorname{Fin}\left(2\right)\to\mathbb{C},\ \forall \rho \in \operatorname{Matrix}\left(\operatorname{Fin}\left(2\right), \operatorname{Fin}\left(2\right), \mathbb{C}\right),\ \operatorname{recordChannel}\left(r, \rho\right) = \rho \iff (\forall i, j \in \operatorname{Fin}\left(2\right),\ \operatorname{recordOverlap}\left(r, i, j\right) \ne 1 \Rightarrow \rho_{ij} = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/EnvironmentRecords.record_channel_fixed_iff_selected_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wojciech H. Zurek (2003). *Decoherence, einselection, and the quantum origins of the classical*. DOI: [10.1103/RevModPhys.75.715](https://doi.org/10.1103/RevModPhys.75.715).

*Commentary.*

For every record r and every qubit matrix rho, recordChannel(r,rho) = rho if and only if, for all i and j, G(i,j) different from one implies rho(i,j) = 0. Here recordChannel acts entrywise by multiplication by G. This theorem does not assume the preceding Gram condition or normalized records; the condition also applies to diagonal entries when G(i,i) is not one.

The fixed-point equation at an entry is (G(i,j) - 1) times rho(i,j) = 0. Since the complex numbers have no zero divisors, an overlap different from one forces that entry to vanish. Conversely, the vanishing condition makes multiplication by G fix every entry. An interpretation as blocks of identical normalized records requires the corresponding normalization assumptions separately.

## References

- Truth anchor: `D5/S3/Quantum/EnvironmentRecords.record_channel_fixed_iff_selected_blocks`
- Truth anchor: `D5/S3/Quantum/EnvironmentRecords.trace_environment_controlled_record_eq_phase_damping`
- Dependency: [D5/S3/Quantum/PointerBasis](PointerBasis.md)
