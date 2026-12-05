# Approach to a pole under repeated identical rows

## Abstract

The deficit of the retained population coordinate admits a geometric bound under a constant acting row.

**Theorem 1.1 (Geometric deficit bound).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow.repeat_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow.repeat_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any row j and any physical initial population q. For every natural time t under the constant acting row j, the deficit of coordinate j from one is nonnegative and at most (1 − q(j))(1 − q(j)/2)ᵗ.

The retained population is nondecreasing. Its one-step gain from a population x on that axis is at least x(1 − x)/2, giving the geometric bound with the initial x = q(j).

**Theorem 1.2 (An occupied retained coordinate tends to one).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow.repeat_tendsto_pole`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow.repeat_tendsto_pole` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any row j and physical initial population q with q(j) > 0. Under the constant acting row j, its population coordinate j tends to one. The positive initial coordinate makes the contraction factor in the deficit bound strictly smaller than one.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow.repeat_deficit`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow.repeat_tendsto_pole`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/Dynamics](Dynamics.md)
