# GaussianPackets

## Abstract

Position Gaussian packet overlaps and their cross Wigner transforms.

**Definition 1.1 (Packet).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.packet`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.packet` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The real normalized vacuum wavefunction at displacement a is pi to the power minus one quarter times exp(-(x-a)²/2).

**Definition 1.2 (Wigner).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For a complex position kernel K, at (q,p) the Wigner transform is the integral of exp(i p u) K(q-u/2,q+u/2) over real u, divided by 2 pi. This is half the source W in real quadrature coordinates and uses dq dp.

**Definition 1.3 (Cross Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.crossKernel`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.crossKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The cross kernel at (x,y) is the real product of the packet at center a evaluated at x and the packet at center b evaluated at y, embedded in the complex numbers.

**Theorem 1.4 (Packet overlap).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.packet_overlap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.packet_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The integral of the product of two packets equals exp(-(a-b)²/4).

**Theorem 1.5 (Gaussian fourier).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.gaussian_fourier`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.gaussian_fourier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For positive b, the angular Fourier integral of exp(-b u²) at frequency t is sqrt(pi/b) exp(-t²/(4b)).

**Theorem 1.6 (Wigner cross Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner_crossKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner_crossKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The cross Wigner function is a Gaussian centered at the midpoint in position, times the oscillatory relative-center phase, divided by pi.

**Theorem 1.7 (Integrable cross integrand).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.integrable_cross_integrand`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.integrable_cross_integrand` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The relative-coordinate Fourier integrand for every pair of packets is integrable.

**Definition 1.8 (Pure Kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.pureKernel`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.pureKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The position kernel of a complex wavefunction is its value at x times the conjugate of its value at y.

**Theorem 1.9 (Integrable packet sum integrand).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.integrable_packet_sum_integrand`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.integrable_packet_sum_integrand` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Every finite packet sum has an integrable relative-coordinate Wigner integrand.

**Theorem 1.10 (Wigner packet sum).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner_packet_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner_packet_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The Wigner transform of a real-scaled finite sum of packets is the sum of all ordered cross Wigner functions times the square of the scaling.

**Theorem 1.11 (Wigner packet sum real).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner_packet_sum_real`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner_packet_sum_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The ordered cross functions pair by complex conjugation, giving a real Wigner transform pointwise.

**Theorem 1.12 (Mem Lp packet).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.memLp_packet`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.memLp_packet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Each packet belongs to Lebesgue complex L².

**Definition 1.13 (Packet Vector).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.packetVector`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.packetVector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The packet as an element of complex Lebesgue L².

**Theorem 1.14 (Inner packet Vector).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.inner_packetVector`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.inner_packetVector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The inner product of two packet vectors is their Gaussian overlap.

## Instability of structured pure-state measurements

Let Uⱼ be fixed complex-linear unitaries on L²(X,μ) and measure only the moduli |Uⱼf|. Uniform stability means the distance min_{|ζ|=1} ‖f−ζg‖₂ is controlled by a constant times the largest measured L² modulus discrepancy for every f,g. Liehr, Omer, Pineau and Taylor prove two-setting uniqueness, five-setting stability and two-setting instability. They ask whether three or four arbitrary settings are enough.

Source and related results in `D5/L/ProcessReconstruction/liehromerpineautaylor2026purestate`.

Partition m settings into two nonempty groups. For each group G, assume unit vectors wₙ and measurable sets Eⱼ,ₙ for j∈G such that the sets are pairwise disjoint in n for each j and ‖1_(Eⱼ,ₙ)^c Uⱼwₙ‖₂→0. Choose N vectors aᵣ from the first group and N vectors bₛ from the second with every squared tail at most 1/N. For a setting in the first group, the total squared mass of Uⱼbₛ inside the disjoint capture sets of the first group is at most one for each s. The symmetric statement holds in the second group. Thus the wrong-support mass summed over all pairs and settings is at most mN, and some pair a,b has a sum at most m/N.

For the chosen pair, split at the capture set in each measurement. The squared L² norm of the pointwise minimum of the two moduli is at most (m+1)/N. The same split in one setting gives |⟨a,b⟩|≤(√m+1)/√N by Cauchy–Schwarz. Orthogonalize b against a to get b′ with ‖b′−b‖₂≤√2 |⟨a,b⟩|. The sign pair f=(a+b′)/√2 and g=(a−b′)/√2 is orthonormal. Use ||z+w|−|z−w||≤2min(|z|,|w|) and the 1-Lipschitz modulus map. The largest modulus discrepancy is O(N⁻¹ᐟ²) while the phase distance is √2.

Every singleton on infinite-dimensional L² localizes using inverse images of normalized indicators on infinitely many disjoint sets of finite positive measure. A finite collection of unitaries in the norm-closed algebra generated by Weyl translations, metaplectic operators, bounded uniformly continuous position multipliers and compact operators jointly localizes on L²(R). Approximate each setting by finite linear combinations of words with operator-norm error ≤1/n. A word containing a compact factor is compact. Every other word sends a fixed packet displaced by z to one displaced by S z up to a scalar phase, with S symplectic and profiles in a precompact subset of L². This follows by commuting Weyl translations through the factors. For a multiplier the translated symbols have a uniform bound and modulus of continuity, hence compact-interval subsequential convergence. Approximation of the precompact profiles on bounded intervals controls the tails and preserves precompactness under multiplication.

Choose a nonzero ray direction v outside the countably many lines where the position component of S v vanishes for any word used in the approximants. Along W(tv) the packets converge weakly to zero, by separation of translations or the Riemann–Lebesgue lemma. Thus compact words vanish in norm. At each step use finitely many capture intervals centered at t times the corresponding nonzero position components. Choose each radius so tails from that finite approximation have norm ≤1/n, then choose t large enough that these intervals avoid all the earlier intervals for their settings and the compact words have norm ≤1/n. The total norm outside the capture sets is ≤3/n. Common right multiplication within one group preserves localization by applying its adjoint to the input sequence. Consequently the criterion applies to a triple having two settings of this form and to a quadruple when it can be partitioned into two such pairs.

There are also near collisions in the supremum over all fractional-Fourier angles. Use 2N coherent packets with centers R wᵢ and wᵢ=(2ⁱ,4ⁱ). Every pairwise difference has distinct slope 2ⁱ+2ʲ. Thus for ℓ_θ(q,p)=q cos θ+p sin θ there is a δ_N>0 such that at most one pair difference has projected absolute value less than δ_N at each θ. Indeed the maximum of the two absolute projections of any two distinct difference directions has a positive minimum over θ, and only finitely many such pairs occur.

Let a and b be the sums of the first and last N packets, each scaled by N⁻¹ᐟ². Each rotated packet has the vacuum Gaussian modulus centered at R ℓ_θ(wᵢ). Truncate each at radius Rδ_N/3, choosing R large enough that the removed norm per packet is ≤1/N. At most one pair of truncated supports overlaps at any angle. The L² norm of the pointwise minimum of the truncated sums is at most N⁻¹ᐟ². The two tails add at most 2N⁻¹ᐟ² uniformly. The off-diagonal Gaussian packet overlaps can all be made ≤N⁻³ by the same choice of large R. Normalization and Gram–Schmidt then perturb the two sums by O(N⁻²), so the orthonormal sign pair gives modulus discrepancy O(N⁻¹ᐟ²) uniformly over all θ. The phase distance stays √2.

The continuous-angle conclusion also follows from the vacuum/high-index Hermite sign pair, using the Filippov–Man’ko tomogram and local Hermite amplitude estimates. For normalized wavefunctions the modulus discrepancy is √2 times their outcome Hellinger distance. The finite-group result and its operator-algebra examples constrain the source's three- and four-setting problem, whose arbitrary-unitary case remains open.

## Three stable settings for real pure states

On nonzero separable atomless L², restrict the pure states to wavefunctions that are real after a global phase. Three complex-linear unitaries that commute with conjugation suffice for uniform modulus stability on this class. The phase distance is at most 2³³ times the largest of the three L² modulus discrepancies. One setting can be the identity.

Three independent Haar orthogonal bases give a finite-dimensional estimate by a sphere-cap bound over all sign choices and a net over pairs. Uniform fourth moments of the lattice expressions pass the estimate to a whole atomless L² space. Including the inverse operators in those expressions makes the limiting settings surjective. Two conjugation-preserving settings admit real orthogonal sign pairs with arbitrarily close data, so three is optimal within that operator class.

In the constructed triple, no pair of settings jointly localizes. A jointly localizing complex sequence could be made real by choosing its larger real or imaginary part, giving a real near-collision with the remaining singleton setting. Conjugate complex inputs from two orthogonal real vectors still give exact equal data for this triple. The existence of uniformly stable arbitrary complex triples and quadruples remains open. The proof is in request #1247.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.crossKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.gaussian_fourier`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.inner_packetVector`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.integrable_cross_integrand`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.integrable_packet_sum_integrand`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.memLp_packet`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.packet`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.packetVector`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.packet_overlap`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.pureKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner_crossKernel`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner_packet_sum`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/GaussianPackets.wigner_packet_sum_real`
