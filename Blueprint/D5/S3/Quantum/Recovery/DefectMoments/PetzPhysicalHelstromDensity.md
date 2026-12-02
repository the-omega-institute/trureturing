# Physical Helstrom density of entropy loss

## Abstract

The physical testing gap gives a density for entropy loss with a sharp dimension-free lower-tail coefficient.

Let T act complex-linearly between finite complex matrix algebras. Let ρ and σ be the input pair, with Q = T(ρ) and P = T(σ). Write Pos(T) for positivity, TP(T) for trace preservation, and Herm(X) for Hermiticity. Inequalities on matrices use the positive semidefinite order, with strict positivity denoting positive definiteness.

**Definition 1.1 (The physical testing gap).**

$$H(u)=\frac{\Vert \rho-u\sigma\Vert_{1}-\Vert Q-uP\Vert_{1}}{2}$$

*Formalization.* `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The norm is the full trace norm. For trace-one positive semidefinite states and a positive trace-preserving map, take a prior 0 < p < 1 on the source. The threshold is (1 − p)/p, and the increase in optimal binary error probability is p times this gap.

**Definition 1.2 (Density in the threshold variable).**

$$g(u)=\frac{H(u)}{u}$$

*Formalization.* `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGapDensity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At positive thresholds the density is the gap divided by the threshold.

**Theorem 1.3 (Equal trace corrections).**

$$\begin{aligned}&\operatorname{TP}(T)\land \operatorname{Herm}(\rho)\land \operatorname{Herm}(\sigma)\land \operatorname{Herm}(Q)\land \operatorname{Herm}(P)\Rightarrow \\&H(u)=\operatorname{Tr}((\rho-u\sigma)_{+})-\operatorname{Tr}((Q-uP)_{+})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGap_eq_forwardProfile_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real threshold the two Hermitian pencils have the same trace. Half the trace norm plus half the trace is the positive-part trace, so the trace terms cancel.

**Theorem 1.4 (Pointwise trace-mass bounds).**

$$\begin{aligned}&\operatorname{Pos}(T)\land \operatorname{TP}(T)\land \rho\ge 0\land \sigma\ge 0\land 0<u\Rightarrow \\&0\le g(u)\land g(u)\le \min (\frac{\operatorname{Tr}(\rho)}{u},\operatorname{Tr}(\sigma))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGapDensity_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive trace-preserving maps contract the trace norm on Hermitian matrices. The triangle inequality bounds the input norm by the sum of the source mass and the threshold times the reference mass. Both signs of the output trace lower-bound its norm. Dividing gives the minimum of the two bounds. For trace-one states the density is at most one.

**Theorem 1.5 (Entropy loss is the total mass).**

$$\begin{aligned}&\operatorname{Pos}(T)\land \operatorname{TP}(T)\land \rho\ge 0\land \sigma>0\land P>0\Rightarrow \\&g\in L^{1}((0,\infty))\land \\&D(\rho,\sigma)-D(Q,P)=\int_{(0,\infty)} g(u)\,\mathrm{d}u\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.relativeEntropyLoss_eq_integral_helstromGapDensity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D denotes the real trace of A(log A − log B), with the zero eigenvalues of A contributing zero. The two references are positive definite. The source and its image may be singular, and their traces need not be one. In Frenkel's forward-profile formula, subtract the input and output integrals on each side of u = 1. Equal pencil traces cancel the correction on (0,1) and the boundary trace term. The two integrable differences join on the positive half-line.

**Theorem 1.6 (Dimension-free lower-tail mass).**

$$\begin{aligned}&\operatorname{Pos}(T)\land \operatorname{TP}(T)\land \rho\ge 0\land \sigma\ge 0\land 0\le \delta\Rightarrow \\&g\in L^{1}((0,\delta])\land \\&\int_{(0,\delta]} g(u)\,\mathrm{d}u\le \delta\operatorname{Tr}(\sigma)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.integral_helstromGapDensity_Ioc_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two trace norms are continuous along the pencils. The density is measurable and bounded by the reference mass on the cutoff interval, which gives integrability and the bound. For a trace-one reference the bound is δ, including for singular references.

**Theorem 1.7 (A two-state family approaches the coefficient one).**

$$\begin{aligned}&0<\varepsilon<1\Rightarrow \exists T:M_{2}(\mathbb{C})\to M_{1}(\mathbb{C}),\rho,\sigma\in M_{2}(\mathbb{C}),\\&\operatorname{Pos}(T)\land \operatorname{TP}(T)\land \rho\ge 0\land \sigma>0\land P>0\land \operatorname{Tr}(\rho)=1\land \operatorname{Tr}(\sigma)=1\land \\&(\forall u\in [0,1], H(u)=(1-\varepsilon)u)\land \\&(\forall \delta\in [0,1], \int_{(0,\delta]} g(u)\,\mathrm{d}u=(1-\varepsilon)\delta)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGap_sharp_example` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take ρ = diag(0,1), σ = diag(1 − ε, ε), and let T send a two-by-two matrix to its trace as a one-by-one matrix. The input pencil has orthogonal positive and negative diagonal parts, while the output pencil is nonnegative on [0,1]. The gap is (1 − ε)u there. For each fixed 0 < δ ≤ 1 its lower-tail mass tends to δ as ε decreases to zero.

For partial trace, this density supplies the physical side of the cutoff comparison with the inverse spectral moment in `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.cutoff_tail_le_of_forward_skew`. Transferring bounds between the two requires identifying the physical measure with the inverse-weighted spectral measure of the conditional pencil. That identification and compression to singular reference supports remain open here.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.cutoff_tail_le_of_forward_skew`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGap`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGapDensity`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGapDensity_bounds`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGap_eq_forwardProfile_sub`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.helstromGap_sharp_example`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.integral_helstromGapDensity_Ioc_le`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.relativeEntropyLoss_eq_integral_helstromGapDensity`
- Dependency: [D5/S3/Quantum/Divergence/FaithfulConditionalGap](../../Divergence/FaithfulConditionalGap.md)
- Dependency: [D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral](../../Divergence/ForwardHockeyStickIntegral.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteTraceDistance](../../Foundation/FiniteTraceDistance.md)
