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

In §V, Rout, Horodecki and Bhattacharya write that “determining the precise critical noise fractions for asymmetric extremal qubit POVMs remains an open theoretical problem.” The family in Theorem IV.3 and Appendix A.3, equation (A30), has positive squared Bloch lengths $q_i$ with $\sum_i q_i=1$, lengths $a_i=\sqrt{q_i}$, and sign rows $+++, +--, -+-, --+$. Its effects are $(I+\sum_i a_i s_i \sigma_i)/4$. The source is a noisy two-qubit singlet with visibility $v\in[0,1]$. A simulator can choose any two-qubit density state and two local mixtures of PVMs with arbitrary stochastic outcome processing. The local random choices are independent of each other and of the state. [Source](https://arxiv.org/pdf/2611.33559v1) · [Preregistration #36219](https://github.com/the-omega-institute/trureturing/issues/36219)

## Motivation

The critical fraction determines when the observed joint distribution certifies that at least one local measurement lies outside projective simulation.

## Gap

Theorem IV.3 gives $\min_i q_i$ as a guaranteed certification tolerance for this family. Section V leaves the exact thresholds of the wider class of asymmetric extremal qubit POVMs open.

## Route

Write $S=\sum_i a_i$. With encoding $x_s=(y_i s_i)_i$, the target covariance is $-v\,\mathrm{diag}(a_i^2 y_i^2)$. Each postprocessed PVM branch contributes a response of rank at most one, with rank zero when the two PVM outcomes have identical readout laws. Its nuclear norm is bounded by half the encoding diameter. The centered Pauli correlation matrix is a contraction for every state by covariance Cauchy–Schwarz. Finite Schatten Hölder bounds $\sqrt v\sum_i a_i y_i$ by half the encoding diameter.

The encoding $y=(1,1,1)$ gives the triangle converse. For the dominant converse, put $b=S-a_k$, use $y_k=a_k$, and put $y_i=b$ at the other two coordinates. In either construction each party independently chooses an edge and assigns its two endpoints to the antipodal outcomes of the branch PVM. The local effects have equal identity coefficients and the required attenuated Bloch coordinates. At saturation the state is the pure singlet. For smaller $v$ the same mixtures act on a noisy singlet at visibility $v/v_*$.

## Falsifier

A simulation above the threshold with an arbitrary two-qubit state and two independent local PVM mixtures would falsify the converse. Failure to realize an entry of the target probability table at saturation would falsify the construction.

## Evidence

The exact probability is $(1-v\sum_i q_i s_i t_i)/16$. The triangle probe has $q=(4/9,4/9,1/9)$, $v_*=18/25$, and numerator rows $(7,27,27,39)$, $(27,7,39,27)$, $(27,39,7,27)$ and $(39,27,27,7)$ over 400. The dominant probe has $a=(719,224,392)/849$, $v_*=720801/896417$, and edge-type weights $(0,7/11,4/11)$. Its numerator rows are $(87808,291648,758433,654945)$, $(291648,87808,654945,758433)$, $(758433,654945,87808,291648)$ and $(654945,758433,291648,87808)$ over 7171336.

## Triage

### What the settlement shows

- **Proved.** [Exact threshold](../D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.lean) gives $2/S^2$ when $2\max_i a_i\le S$ and $1/(a_k^2+(S-a_k)^2)$ when $2a_k\ge S$. The forms agree at equality. The critical white-noise fraction is $1-v_*$.
- **Proved.** Independent mixtures of edge PVMs on the ideal singlet attain the threshold. At zero visibility the uniform law is realizable. At unit visibility every positive normalized triple requires a local measurement outside projective simulation.
- **Open.** The exact critical fractions for the wider class in §V.

## ASSUMED-UNVERIFIED

Four-slot registration is unfinished under the itemized Stage A exception for [#36219](https://github.com/the-omega-institute/trureturing/issues/36219). The scoped Lean report verifies the declarations and their axiom closures. Owner-mirror evidence for these theorem statements remains open.

| Owner and declarations | Missing binding evidence |
| --- | --- |
| Qubit.projector_pair | A readout of the two matrix-valued outcomes that binds Hermiticity, idempotence and their joint normalization under lawful variation. |
| Qubit.simulable_iff_general | A dependent readout binding both existential mixtures, their stochastic maps, and the same output effects in the two representations. |
| Qubit.centered_pauli_bound | A state-and-axis readout binding the Born moments, centered subtraction and norm bound with a lawful witness of dependence. |
| Covariance.projective_covariance_bound | A complete telescope for arbitrary finite label types, realizable distributions, and the same encoded covariance and diameter in all slots. |
| EvenSign.born_eq_target | A trace readout binding the arbitrary real length triple and local scalars, source visibility in the closed unit interval, and both outcome labels to the trace and target expression. |
| EvenSign.source_measurement | A readout binding the positive normalized squared lengths, the effects at local visibility one, and source visibility in the closed unit interval to positivity, POVM normalization and the joint law for every label pair. |
| EvenSign.threshold_attainment | A readout binding the explicit local edge mixtures and noisy singlet at source visibility one to each branch's closed form, including the dominant construction for every coordinate. |
| EvenSign.exact_threshold | A readout binding the realization predicate and the upper bound on visibility in both directions under each branch guard. |
| EvenSign.visibility_endpoints | A readout binding the same positive triple of squared norm one to realizability at zero visibility and strict exclusion at unit visibility. |
