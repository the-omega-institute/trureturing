---
bibkey: wuwulishifei2026dynamicimaginarity
authors: Chuanfa Wu; Zhaoqi Wu; Mao-Sheng Li; Fei Shi; Shao-Ming Fei
year: 2026
title: Operational characterization of dynamic imaginarity
doi: null
url: https://arxiv.org/abs/2611.36807v1
claim: "Theorem 3 bounds exact channel conversion rates for free superchannels with a CPTP induced normalized-Choi map. Proposition 12 gives the exact pure replacement rate."
strata_touched:
  - D5/S3/Quantum/Divergence/UnifiedImaginarityMonotoneComparison
license: citation-only
triage: anchor
---

## Verified locators

Definition 1 uses real Kraus preprocessors and postprocessors, allowing memory. Equation (16) imposes trace preservation of the induced map on the complete Choi operator space. Theorem 3 bounds the corresponding restricted rate by the ratio of two negative log fidelities. Proposition 12 gives the rate for pure replacement channels. The discussion asks whether analogous results hold for broader free superchannels. [Definitions](https://arxiv.org/html/2611.36807v1#S2) · [Theorem 3 and Proposition 12](https://arxiv.org/html/2611.36807v1#S5) · [Open question](https://arxiv.org/html/2611.36807v1#S7)

## Input selection and exact rate

A deterministic real reset selects the imaginary branch of a channel that is otherwise real on the remaining basis inputs. A real one-bit memory gives the reverse simulation using one pure replacement. The normalized-Choi fidelity averages over the branches and gives a rate ratio below one, while exact conversion has rate one. This addresses the literal extension of the restricted bound. Channel-divergence measures are a separate line of prior work for corrected bounds. [Proof](../../Blueprint/D5/S3/Quantum/Divergence/UnifiedImaginarityMonotoneComparison.md#input-selection-and-dynamic-imaginarity) · [Tian and Sun](https://doi.org/10.1103/np2q-68s8) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1275)

Regularizing the worst common-probe fidelity gives a bound for the exact rate under all real superchannels. Applying it to the same branch family recovers the pure replacement rate because the minimizing probe selects the resource branch at every use. The stabilized divergence framework predates this application. [Dynamical resource measures](https://arxiv.org/abs/1906.03517) · [Channel imaginarity measures](https://doi.org/10.1103/np2q-68s8)
