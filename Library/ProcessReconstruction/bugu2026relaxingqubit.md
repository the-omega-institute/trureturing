---
bibkey: bugu2026relaxingqubit
authors: Sinan Bugu
year: 2026
title: Exact optimal single-shot discrimination of a relaxing qubit under continuous measurement
doi: null
url: https://arxiv.org/abs/2612.03896v1
claim: "Section III gives the continuous-record likelihood, and Section IX describes the finite-bin Gaussian mixture with continuous relaxation times."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

# Sampling a relaxing-qubit readout

The two hypotheses have different initial measurement drifts. In the
excited hypothesis an independent exponential relaxation returns the
qubit to the ground drift. Section III gives the continuous likelihood.
Section IX integrates the physical continuous jump time within each
measured bin. The earlier optimal-filter and finite-bin models supply
the corresponding likelihood ingredients. [Bugu, §§III and IX](https://arxiv.org/html/2612.03896v1) · [Ng and Tsang](https://arxiv.org/html/1405.7262v3#S3.SS6) · [D’Anjou and Coish](https://arxiv.org/html/1311.2979v1#S3.SS2)

For a positive fixed horizon and relaxation rate, distinct drifts and
positive priors, every finite deterministic partition strictly raises
optimal Bayes error when a relaxation may go unobserved. As the mesh
vanishes, the excess error is K Σⱼ hⱼ³g(aⱼ) + o(Σⱼ hⱼ³), where hⱼ is
the width and aⱼ is the left endpoint. The positive continuous profile
g is an expectation in the Brownian bridge experiment at the full
likelihood threshold. The coefficient uses the integrated within-bin
bridge covariance hⱼ³/12.

Equal widths give loss of order n⁻². The asymptotically optimal
partition into n intervals assigns equal masses under the density
proportional to the cube root of g. If every emission is flagged in the
independent flag model, the terminal increment and the flag already
achieve the continuous-record Bayes error. The original finite-time
continuous-record Bayes error remains a separate evaluation problem.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1353)
