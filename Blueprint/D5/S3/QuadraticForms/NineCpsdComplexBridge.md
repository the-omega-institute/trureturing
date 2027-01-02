# Complex and real order-nine CPSD equality

## Abstract

NineCpsdComplexBridge

Using the protected OmegaMath.ComplexRealification block matrix map, this module proves that positive Hermitian factors realify to real PSD factors, and scaling by one over sqrt(2) preserves the entire literal trace Gram. Conversely the entrywise real-to-complex inclusion preserves positivity and the trace Gram. Hermitian trace products are exactly real. Thus the actual complex and real order-nine CPSD cones are the same sets; the native real nonclosedness theorem transfers to the complex convention. This is a companion layer of the same public order-nine problem, not a new problem count.

**Theorem 1.1 (Realification psd).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realificationPsd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.realificationPsd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected complex realification map sends every complex Hermitian PSD matrix to an actual real symmetric PSD matrix.

**Theorem 1.2 (Realification trace).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realificationTrace`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.realificationTrace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace of the realification is twice the real part of the complex trace.

**Theorem 1.3 (Real gram factor psd).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realGramFactorPsd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.realGramFactorPsd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scaling the realified matrix by the reciprocal of sqrt(2) preserves PSD.

**Theorem 1.4 (Real gram factor trace).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realGramFactor_trace`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.realGramFactor_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scaled realification preserves every literal trace Gram contact exactly.

**Theorem 1.5 (Complex gram realization).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexGramRealization`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexGramRealization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every complex Hermitian PSD nine-factor Gram has a real PSD realization on the direct sum of two copies of its ambient space.

**Theorem 1.6 (Complex gram forces rational).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexGramForcesRational`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexGramForcesRational` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual finite complex PSD Gram with the nine-outcome conditions has a rational parameter.

**Theorem 1.7 (Complexification psd).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexificationPsd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexificationPsd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Entrywise real-to-complex inclusion preserves PSD using the actual Gram-square representation.

**Theorem 1.8 (Complexification trace gram).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexificationTraceGram`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexificationTraceGram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Entrywise complexification of nine real matrices preserves every trace Gram entry.

**Theorem 1.9 (Hermitian trace real).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.hermitianTraceReal`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.hermitianTraceReal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace of the product of any two complex Hermitian matrices is exactly real, so the complex trace Gram uses the ordinary trace.

**Theorem 1.10 (Real complex cpsd9eq).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realComplexCpsd9Eq`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.realComplexCpsd9Eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual real and complex order-nine CPSD sets coincide, by both explicit transports and finite coordinate reindexing.

**Theorem 1.11 (Complex cpsd9not closed).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexCpsd9NotClosed`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexCpsd9NotClosed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual complex order-nine CPSD cone is not closed by equality with the independently formalized real cone.

## References

- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexCpsd9NotClosed`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexGramForcesRational`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexGramRealization`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexificationPsd`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.complexificationTraceGram`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.hermitianTraceReal`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realComplexCpsd9Eq`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realGramFactorPsd`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realGramFactor_trace`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realificationPsd`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdComplexBridge.realificationTrace`
- Dependency: [D5/S3/QuadraticForms/NineCpsdNonclosure](NineCpsdNonclosure.md)
