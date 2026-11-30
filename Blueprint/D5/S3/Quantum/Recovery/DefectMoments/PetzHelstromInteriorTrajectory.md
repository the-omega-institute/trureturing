# The interior entropy-loss trajectory

## Abstract

The interior entropy-loss trajectory.

**Theorem 1.1 (The affine change of threshold).**

Lean statement: `D5/S3/Quantum/Recovery/DefectMoments/PetzHelstromInteriorTrajectory.relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzHelstromInteriorTrajectory.relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Péter E. Frenkel (2023). *Integral formula for quantum relative entropy implies data processing inequality*. DOI: [10.22331/q-2023-09-07-1102](https://doi.org/10.22331/q-2023-09-07-1102). URL: <https://arxiv.org/abs/2208.12194>.

*Commentary.*

Let T be a positive trace-preserving complex-linear map between matrix algebras on arbitrary finite index types. Let R and X be positive semidefinite, with ker X⊆ker R and ker T(X)⊆ker T(R). For every 0<t<1 put Rₜ=(1−t)X+tR. The gap function u↦H(u)/(1−t+tu) is integrable over u>0, where H(u) is the difference of the positive-part traces of R−uX and T(R)−uT(X). Its integral is the real trace-log loss of Rₜ relative to X under T, divided by t². The change of variables y=1−t+tu uses the vanishing of the gap at nonpositive u.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzHelstromInteriorTrajectory.relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support`
- Dependency: [D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported](../../Divergence/ForwardHockeyStickIntegral/Supported.md)
