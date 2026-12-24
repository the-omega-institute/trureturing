# The sharp remainder of a weighted finite readout

## Abstract

A finite outcome energy budget fixes the sharp weighted readout remainder.

**Theorem 1.1 (Finite energy controls the change in the optimal weighted score).**

Lean statement: `D5/S3/Analytic/FiniteReadoutEnvelope.sharp_finite_readout_envelope`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/FiniteReadoutEnvelope.sharp_finite_readout_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each candidate has primary score A−d and a transverse score. Contributions of finitely many outcomes bound the increase over the transverse reference V. Their change is bounded by L times the product of the two outcome norms. The first squared-norm sum is at most N and the second is at most d/g².

Cauchy–Schwarz bounds the increase in the transverse score by K√d, with K=L√N/g. When weights 2−ε and ε are applied, the best possible improvement over (2−ε)A+εV is at most ε²K²/[4(2−ε)]. The baseline candidate gives the lower bound. The completed square also bounds the primary deficit of an optimizer.

A one-outcome real model with two candidates realizes the upper bound. Its first energy is N and its second candidate has √d=εK/[2(2−ε)]. The theorem assumes L,N≥0, g>0 and 0≤ε<2. These give a positive energy-control coefficient and primary penalty, while allowing N or either gain factor to be zero.

## References

- Truth anchor: `D5/S3/Analytic/FiniteReadoutEnvelope.sharp_finite_readout_envelope`
