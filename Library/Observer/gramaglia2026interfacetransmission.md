---
bibkey: gramaglia2026interfacetransmission
authors: Elisa Gramaglia; Andreas Karch; Hirosi Ooguri; Mianqi Wang
year: 2026
title: "Entanglement Across A Conformal Interface Is Bounded Below By Energy Transmission"
doi: 10.48550/arXiv.2611.39186
url: https://arxiv.org/abs/2611.39186v1
claim: "For compact unitary two-dimensional conformal interfaces, the mixed endpoint entropy derivative and null strong subadditivity give c_LR ≤ c_eff under the stated regulator hypotheses. Section IV asks about continuum Markov structure and classification at saturation."
strata_touched: []
license: citation-only
triage: anchor
---

# Conformal interface transmission and recovery

Gramaglia et al. identify the energy transmission coefficient with the derivative of the finite entropy as a function of logarithmic cross ratio at the symmetric interval. The effective central charge comes from its limiting slope. Null strong subadditivity gives convexity. Saturation is equivalent to affine dependence and exact vanishing of the corresponding null entropy defects. [Primary text, §§II and IV](https://arxiv.org/html/2611.39186v1#S2)

In the free massless Dirac junction with constant unitary scattering, the eigenchannel entropy and cross stress-tensor formulas give the sharp bound (c_{mathrm{eff}}-c_{LR}geoperatorname{Tr}[T(I-T)]/4) for (T=t^*t). The second divided difference of the single-channel entropy is monotone, and the derivative at full transmission is (3/4). The bound controls the squared Hilbert–Schmidt distance to the projection onto transmission eigenvalues at least (1/2). The endpoint classification and eigenchannel decomposition are prior results. Brehm derives the endpoint slope in Eq. (89). The bound uses the monotonicity of the divided difference on the complete transmission range. [Karch et al.](https://arxiv.org/abs/2404.01515) · [Capizzi et al.](https://arxiv.org/abs/2205.04722) · [Brehm, Eq. (89)](https://arxiv.org/html/2011.10795#S4.E89) · [Proof](../../Blueprint/D5/S3/Quantum/Divergence/QuantumRelativeEntropyDefectComposition.md#sharp-stability-of-free-dirac-interface-transmission)

Vanishing conditional mutual information along compatible nested matrix observations gives exact normal state recovery by compactness and faithful-state continuity. Conversely, a proper inclusion with a cyclic fixed spectator has a uniform positive vacuum reconstruction error, witnessed by a local matrix element and the multiplicative domain. Any compatible matrix approximation of that inclusion has conditional mutual information bounded away from zero in the limit inferior. Identifying the physical null algebras with such a compatible cutoff remains part of the continuum interface problem. [Finite recovery](https://arxiv.org/abs/1410.0664) · [Null geometry](https://arxiv.org/abs/2307.14434) · [Proof](../../Blueprint/D5/S3/Quantum/Divergence/QuantumRelativeEntropyDefectComposition.md#continuum-recovery-from-nested-matrix-observations) · [Lean request #1215](https://github.com/the-omega-institute/trureturing-requests/issues/1215)
