# Norm ratio and fidelities of implicit quaternion steps

## Abstract

The squared-norm ratio of a weighted implicit quaternion step with a pure generator, and the projective and signed fidelities of both halves of a midpoint step.

Quaternions have rational coordinates, and |x|² is the sum of their squares. The real part is written re(x). The start of a step is written y and its end x.

The projective fidelity of two nonzero quaternions is projective(a, b) = (a·b)²/(|a|² |b|²), and the signed fidelity of two unit quaternions is signed(a, b) = (1 + a·b)/2. The midpoint equation (1 − s) x = (1 + s) y describes the first half of a step from y to x conj(y) x, and the second half leads from x to x conj(y) x.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The ratio of the squared norms).**

$$\forall c \in \mathbb{Q},\; \forall a \in RationalQuaternions, y \in RationalQuaternions, x \in RationalQuaternions,\; \left(\operatorname{re}\left(a\right) = 0 \land {(1 + c \cdot a)} \cdot x = {(1 - {(1 - c)} \cdot a)} \cdot y\right) \Rightarrow \left|x\right|^{2} = \frac{1 + {(1 - c)}^{2} \cdot \left|a\right|^{2}}{1 + c^{2} \cdot \left|a\right|^{2}} \cdot \left|y\right|^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/MidpointHalfSteps.weighted_step_norm_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The start y may have any norm. The weight one half gives the ratio one.

This is Omega.Calculus.MidpointDrift.step_normSq_ratio.

**Theorem 1.2 (The projective fidelities of both halves).**

$$\forall s \in RationalQuaternions, y \in RationalQuaternions, x \in RationalQuaternions,\; \left(\left(\operatorname{re}\left(s\right) = 0 \land y \ne 0\right) \land {(1 - s)} \cdot x = {(1 + s)} \cdot y\right) \Rightarrow \left(\operatorname{projective}\left(y, x\right) = {(\frac{1 - \left|s\right|^{2}}{1 + \left|s\right|^{2}})}^{2} \land \operatorname{projective}\left(x, x \cdot {\overline{y}} \cdot x\right) = {(\frac{1 - \left|s\right|^{2}}{1 + \left|s\right|^{2}})}^{2}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/MidpointHalfSteps.midpoint_projective_half_steps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The start y has to be different from zero and need not have norm one.

This is Omega.Calculus.MidpointDrift.midpoint_projective_kernel.

**Theorem 1.3 (The signed fidelities of both halves).**

$$\forall s \in RationalQuaternions, y \in RationalQuaternions, x \in RationalQuaternions,\; \left(\left(\operatorname{re}\left(s\right) = 0 \land \left|y\right|^{2} = 1\right) \land {(1 - s)} \cdot x = {(1 + s)} \cdot y\right) \Rightarrow \left(\operatorname{signed}\left(y, x\right) = \frac{1}{1 + \left|s\right|^{2}} \land \operatorname{signed}\left(x, x \cdot {\overline{y}} \cdot x\right) = \frac{1}{1 + \left|s\right|^{2}}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/MidpointHalfSteps.midpoint_signed_half_steps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Calculus.MidpointDrift.midpoint_signed_kernel.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/MidpointHalfSteps.midpoint_projective_half_steps`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/MidpointHalfSteps.midpoint_signed_half_steps`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/MidpointHalfSteps.weighted_step_norm_ratio`
