---
slug: rout-horodecki-bhattacharya-2026-even-sign-qubit-noise
bibkey: routhorodeckibhattacharya2026projectivesimulation
doi: null
url: https://arxiv.org/abs/2611.33559v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.exact_threshold
---

# Exact noise thresholds for the even-sign four-outcome qubit family

## Problem

Rout, Horodecki and Bhattacharya ask in §V for the precise critical noise fractions of asymmetric extremal qubit POVMs. The family in Theorem IV.3 and Appendix A.3, equation (A30), has positive squared Bloch lengths (q_i) with (sum_i q_i=1), lengths (a_i=sqrt{q_i}), and the sign rows (+++, +--, -+-, --+). Its effects are ((I+sum_i a_i s_isigma_i)/4). The source state is the noisy two-qubit singlet at visibility (vin[0,1]). Each simulator may choose any two-qubit density state and two independently randomized local PVM mixtures with classical outcome postprocessing. [Source](https://arxiv.org/pdf/2611.33559v1) · [Preregistration #36219](https://github.com/the-omega-institute/trureturing/issues/36219)

## Motivation

The critical fraction determines when the observed joint distribution certifies that at least one local measurement lies outside projective simulation.

## Gap

Theorem IV.3 gives (min_i q_i) as a guaranteed certification tolerance for this family. Section V leaves the exact threshold of the wider class of asymmetric extremal qubit POVMs open.

## Route

Write (S=sum_i a_i). With outcome encoding (x_s=(y_i s_i)_i), the covariance is (-v,mathrm{diag}(a_i^2 y_i^2)). A single postprocessed projective branch contributes a rank-one response. Its nuclear norm is bounded by half the encoding diameter because its two readout means are convex combinations of encoded outcomes. The shared state's centered Pauli correlation matrix is contractive by covariance Cauchy–Schwarz. Finite Schatten Hölder then bounds (sqrt vsum_i a_i y_i) by half the encoding diameter.

The encoding (y=(1,1,1)) gives the triangle bound. If (a_k) is dominant, put (b=S-a_k) and use (y_k=a_k), (y_i=b) for (i
e k). In both regimes each party independently draws an edge and assigns its two endpoints to the antipodal outcomes of the branch PVM. The weights and axes give equal identity coefficients and the required attenuated Bloch coordinates. At saturation the state is the pure singlet. For any smaller visibility the construction uses the same pair of mixtures with a noisy singlet at visibility (v/v_*).

## Falsifier

A simulation above the threshold with a two-qubit state and independently chosen local projective simulations would falsify the converse. Failure to realize any entry of the four-by-four probability table at saturation would falsify the construction.

## Evidence

The exact probability is ((1-vsum_iq_i s_i t_i)/16). The triangle probe has (q=(4/9,4/9,1/9)) and (v_*=18/25), with numerator rows ((7,27,27,39),(27,7,39,27),(27,39,7,27),(39,27,27,7)) over 400. The dominant probe has (a=(719,224,392)/849), (v_*=720801/896417), and edge-type weights ((0,7/11,4/11)).

## Triage

### What the settlement shows

- `EvenSign.exact_threshold` gives the inclusive threshold (2/S^2) when (2max_i a_ile S) and (1/(a_k^2+(S-a_k)^2)) when (2a_kge S). The forms agree at equality. The critical white-noise fraction is (1-v_*).
- `EvenSign.threshold_attainment` gives saturation with independently mixed edge PVMs on the ideal singlet. `EvenSign.visibility_endpoints` gives simulation at zero visibility and excludes it at unit visibility for every positive normalized triple.
- The exact critical fraction outside the (A30) family remains open here.
