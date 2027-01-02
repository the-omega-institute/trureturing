# Exact real order-nine CPSD width

## Abstract

NineCpsdRankLower

This module gives the exact real CPSD rank 2q of the order-nine Gram family for every reduced positive rational p/q below one. In any finite realization, common-support spectral diagonalization and actual idempotent masks give the denominator divisibility 2q divides p times each nonzero sector cardinality. An ambient width below 2q forces one nonzero sector of cardinality q; the first half-diagonal contact then forces q even, while the denominator divisibility forces p even, contradicting coprimality. This proves the full real lower bound, including even numerators. The native weighted assembly supplies a width-2q witness. It is a quantitative companion to the same order-nine nonclosure theorem, not a separate public problem count, and does not assert rational Gram entries or complex rank lower bound in this file.

**Theorem 1.1 (Mask trace).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.maskTrace`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.maskTrace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual spectral-sector diagonal mask has trace exactly the number of indices in its sector.

**Theorem 1.2 (Mask idem).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.maskIdem`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.maskIdem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every spectral-sector mask is an actual idempotent matrix.

**Theorem 1.3 (Diagonal entry zero).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.diagonalEntryZero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.diagonalEntryZero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A matrix commuting with a diagonal matrix has zero entries between distinct eigenvalues.

**Theorem 1.4 (Mask comm).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.maskComm`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.maskComm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A spectral-sector mask commutes with every matrix commuting with the original diagonal.

**Theorem 1.5 (Diagonal support mask).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.diagonalSupportMask`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.diagonalSupportMask` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero-eigenvalue sector mask is unchanged by the nonzero-support projection.

**Theorem 1.6 (Sector idem).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorIdem`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.sectorIdem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of commuting genuine idempotents, one a sector mask, is idempotent.

**Theorem 1.7 (Inverse diag preserves comm).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.inverseDiagPreservesComm`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.inverseDiagPreservesComm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Inverse-diagonal normalization preserves commutation with the original diagonal.

**Theorem 1.8 (Weighted sector divisibility).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.weightedSectorDivisibility`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.weightedSectorDivisibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integer traces of the five actual sector idempotents and the weighted relation force 2q to divide p times the sector cardinality.

**Theorem 1.9 (Sector denominator).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorDenominator`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.sectorDenominator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The denominator divisibility holds on every nonzero spectral sector of the normalized support.

**Theorem 1.10 (Sector card equal).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorCardEqual`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.sectorCardEqual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the ambient width is below 2q, each nonempty sector with the denominator divisibility has exactly q indices.

**Theorem 1.11 (Sector disjoint).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.sectorDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct eigenvalue sectors have disjoint index sets.

**Theorem 1.12 (Sector card sum bound).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorCardSumBound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.sectorCardSumBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The total cardinality of two distinct sectors cannot exceed the ambient finite width.

**Theorem 1.13 (Diagonal width lower).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.diagonalWidthLower`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.diagonalWidthLower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every diagonal common-support realization satisfying the weighted relation and the half-diagonal trace constraint has width at least 2q; the single-sector exceptional case implies both numerator and denominator even, contradicting coprimality.

**Theorem 1.14 (Common support width lower).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.commonSupportWidthLower`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.commonSupportWidthLower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound applies on arbitrary Hermitian nonzero common support via unitary diagonalization, including singular common support.

**Theorem 1.15 (Gram width lower).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.gramWidthLower`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.gramWidthLower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite real PSD Gram meeting the literal nine-outcome Gram conditions and the first diagonal contact one half has width at least 2q.

**Theorem 1.16 (Normalized rank witness).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.normalizedRankWitness`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.normalizedRankWitness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual native projection assembly gives an explicit PSD Gram witness at width 2q satisfying all rank-forcing Gram conditions.

**Theorem 1.17 (Exact real cpsd width).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdRankLower.exactRealCpsdWidth`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdRankLower.exactRealCpsdWidth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Existence of the native PSD Gram at width 2q and a universal lower bound of 2q for every other finite real PSD realization establish exact real CPSD rank.

## References

- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.commonSupportWidthLower`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.diagonalEntryZero`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.diagonalSupportMask`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.diagonalWidthLower`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.exactRealCpsdWidth`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.gramWidthLower`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.inverseDiagPreservesComm`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.maskComm`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.maskIdem`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.maskTrace`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.normalizedRankWitness`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorCardEqual`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorCardSumBound`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorDenominator`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorDisjoint`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.sectorIdem`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdRankLower.weightedSectorDivisibility`
- Dependency: [D5/S3/QuadraticForms/NineCpsdAssembly](NineCpsdAssembly.md)
- Dependency: [D5/S3/QuadraticForms/NineCpsdRecovery](NineCpsdRecovery.md)
