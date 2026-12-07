---
bibkey: baumann2026tomographydistortion
authors: Attila Baumann, Zsolt Kis, János Koltai, and Gábor Vattay
year: 2026
title: Transition from Statistical to Hardware-Limited Scaling in Photonic Quantum State Reconstruction
doi: 10.1103/3gsc-krrq
url: https://arxiv.org/abs/2603.12235v2
claim: Photonic state reconstruction under coherent optical circuit distortion reaches a hardware-dependent error floor, and the authors ask about learning the distortion from observations.
strata_touched: []
license: citation-only
triage: anchor
---

# Learning optical distortion from calibration

Section IV.1 models the device by the nominal interferometer followed on the right by an effective fixed input factor. Section V asks whether inversion can learn the distorted unitary measure. [Effective model](https://arxiv.org/html/2603.12235v2#S4.SS1) · [Published question](https://arxiv.org/html/2603.12235v2#S5)

For a fixed factor, known upstream calibration states identify a right coset of their common stabilizer. Two phase-referenced pure two-photon inputs, or one suitable rank-two mixed input, identify the factor up to global phase. One pure two-photon input always leaves a sign ambiguity. The proof also bounds calibration error from the labelled Haar photon-counting law. [Analytic proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1097)
