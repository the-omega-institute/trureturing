# Joint calibration of a fixed detector effect

## Abstract

Two calibration inputs with positive sector floors bound the error of one fixed detector effect.

**Theorem 1.1 (Squared detector error from two wrong-outcome weights).**

$$(E-P)^{2} \leq \operatorname{min}(1, \operatorname{max}(\frac{e_{+}}{\lambda_{+}}, \frac{e_{-}}{\lambda_{-}})) I\quad\land\quad((e_{+}=0 \land e_{-}=0) \Rightarrow E=P)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/JointEffectCalibration.sq_sub_le_of_joint_calibration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite complex matrix space, let E be one fixed effect with 0 ≤ E ≤ I, let P be an orthogonal projection, and put Q = I − P. Matrix inequalities use Loewner order. The unnormalized calibration matrices X₊ and X₋ must satisfy λ₊P ≤ X₊ and λ₋Q ≤ X₋ with positive real floors λ₊ and λ₋. These inequalities imply positivity of both inputs and give coverage of the entire respective sectors. The inputs may have different traces and may include weight outside those sectors.

Write e₊ = Re Tr((I − E)X₊) for the miss weight and e₋ = Re Tr(EX₋) for the false-click weight. Both traces use the identical effect E, with I − E giving its complementary outcome. These are absolute weights on the unnormalized inputs. When a positive upstream selection factor multiplies one input, it multiplies that input’s wrong weight and its certified floor by the same factor.

Trace positivity against each floor bounds the trace of the corresponding wrong-outcome compression. A positive compression is bounded by its trace times the sector projection, and an effect is also bounded by the identity. The sum of the two compressions minus (E − P)² is the positive semidefinite E − E². If both wrong weights vanish, the Hermitian difference E − P has square zero and therefore vanishes.

For a folded Bell application, fix the Bell record and pair-detector setting. A regional application requires an identification of the full admitted detector input space, evidence that its pulled-back effect is identical for both calibration preparations and the production readout, and joint preparation support certifying both floors after selection.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/JointEffectCalibration.sq_sub_le_of_joint_calibration`
