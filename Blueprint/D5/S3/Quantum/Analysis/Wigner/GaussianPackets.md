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
