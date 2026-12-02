---
bibkey: gieselsathe2026interactingclocks
authors: Kristina Giesel; Ashay Sathe
year: 2026
title: "Relational open quantum systems: Master equations with interacting quantum clocks from microscopic models"
doi: 10.48550/arXiv.2611.36434
url: https://arxiv.org/abs/2611.36434v1
claim: "The full interacting constraint can define the clock-effect covariance through spectral dressing, and Section IV.C leaves the periodic interacting case for future work."
strata_touched:
  - D5/S3/Quantum/ClockGlobalContrast
license: citation-only
triage: anchor
---

# A prescribed period for an interacting clock

## Verified locator

Section IV.C treats the interacting two-qubit clock and identifies its periodic case as future work. [arXiv v1](https://arxiv.org/abs/2611.36434v1) · [DOI](https://doi.org/10.48550/arXiv.2611.36434) · [Section IV.C](https://arxiv.org/html/2611.36434v1#S4.SS3)

## Periodic covariant readout

The finite-dimensional clock-effect orbit depends on the specified full constraint H, the positive constant ℏ and the prescribed period T. An effect seed A evolves by conjugation under exp(−itH/ℏ). In an energy eigenbasis, a seed entry can survive periodicity only between eigenvectors with the same eigenphase of exp(−iTH/ℏ). The normalized period average sets the compression on each exact-energy block equal to the identity. The two conditions are sufficient by averaging the nonzero resonant Bohr frequencies over a period. [Giesel and Sathe, Sections III.A and IV.C](https://arxiv.org/html/2611.36434v1) · [Chataignier et al.](https://arxiv.org/abs/2409.06479)

For the qubit-derived spectral cap 0≤A≤2I, let Q=A−I. In an eigenphase sector of dimension N with largest exact-energy multiplicity M, the maximum of the real trace of Q squared is 2 min(floor(N/2),N−M). A matching of distinct energy labels attains it by a swap on every matched pair. Each sector has an independent constraint, so the global squared Hilbert–Schmidt contrast is the sum of the sector maxima. The sharp qubit seed spectrum is achievable precisely when each sector has even dimension and its largest exact-energy multiplicity is at most half its dimension. The conditional expectations within sectors and the phase reduction are finite-dimensional. [Cassinelli, De Vito and Toigo](https://arxiv.org/abs/quant-ph/0212147) · [Cain](https://doi.org/10.1016/0024-3795(81)90176-2)

In the paper's two-qubit model, write ζ=√((ℏω)²+α²). The energies are given by 2(β+ζ), 2(β−ζ) and a zero doublet. At β=ℏω−ζ with 0<ζ−ℏω<ℏω/4, exactly one nonzero level shares the return phase of the zero doublet at T=2π/ω. The maximum contrast is two. Pairing the positive-energy level with one zero vector gives an alternative clock effect that is exactly periodic and yields nonconstant conditional system coherence for that zero-energy input. For this effect the general square-root update in Eq. (14) provides the conditional state. The sharp seed used in the paper retains both off-diagonal couplings. Its period requires both frequencies to be resonant.

The clock reading has a uniform Born outcome density on the specified physical zero-energy input. The constant effect A=I has the same clock statistics, while its conditional system state is constant. The discrepancy is in the conditional instrument, with the subsystem split and update fixed. The construction uses a Hamiltonian and period as inputs to the quantum model.
