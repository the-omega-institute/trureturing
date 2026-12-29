# Actual physical axial projection curvature for a real Hopf Gram pencil

## Abstract

KramersPhysicalGramDefect

**Theorem 1.1 (Exact weighted physical Gram defect).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect.physical_gram_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect.physical_gram_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three actual real matrices with the stated middle Gram chord, actual unit row orientations, and a coefficient vector realizing the middle orientation, the weighted sum of squared endpoint residuals is exactly twice the coefficient's dot product with the signed physical axial projection chord defect.

**Theorem 1.2 (Quantitative transported projection difference bound).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect.physical_gram_defect_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect.physical_gram_defect_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual endpoint column unit norms give a squared projection operator bound by finite Cauchy-Schwarz; the weighted endpoint difference estimate and exact defect identity then bound the literal transported projection residual. This is a genuine quantitative finite matrix consequence, without assuming a norm estimate or chord equality for the physical projections.

**Theorem 1.3 (Constant coherent signed axial projections are impossible).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect.constant_projection_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect.constant_projection_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual unit Hopf columns give zero diagonal in the endpoint Gram difference. Positive oriented component-profile Vandermondes in the supplied row order, using the protected KramersTripleVandermonde definition and the literal Gram chord, force its strict positive off-diagonal entries. These imply invertibility; the middle frame's invertibility is derived, not postulated. The exact Gram defect then excludes equal literal signed projections across all three physical unit orientations. The accompanying written proof supplies the independent-quartet Gram pencil and physical gauge attachment; equal unsigned magnitudes with incoherent projective signs, and arbitrary dimension-six MUB quartets, are not asserted excluded.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect.constant_projection_impossible`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect.physical_gram_defect`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhysicalGramDefect.physical_gram_defect_bound`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersTripleVandermonde](KramersTripleVandermonde.md)
