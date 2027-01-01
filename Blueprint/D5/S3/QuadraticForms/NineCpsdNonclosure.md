# Nonclosedness of the real order-nine CPSD cone

## Abstract

NineCpsdNonclosure

This is the complete real order-nine CPSD nonclosedness theorem. The cone is defined as the set of nine-by-nine trace Grams of nine real positive semidefinite matrices of any finite size. The actual alternating assembly supplies normalized Grams for every rational parameter p/q strictly between zero and one. The 81-entry box is compact, the six literal Gram conditions define a closed joint locus and every finite realization forces a rational parameter even with singular common support. Hypothetical closedness therefore produces a compact parameter image containing sqrt(2)/2, contradiction. This proves the public order-nine question of Abbasi, Klingler and Netzer (LAA 677, 2023, arXiv:2012.06471v3 section 2). It does not claim orders five through eight, rational approximant entries, or the exact rank lower bound in this module.

**Theorem 1.1 (Gram membership rational).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.gramMembershipRational`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.gramMembershipRational` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership in the literal order-nine real CPSD set and the six Gram conditions force the parameter to be rational.

**Theorem 1.2 (Trace psd product nonneg).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.tracePsdProductNonneg`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.tracePsdProductNonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace of the actual product of two real PSD matrices is nonnegative.

**Theorem 1.3 (Projection product bound).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.projectionProductBound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.projectionProductBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace product of two arbitrary symmetric idempotents lies between zero and the ambient finite dimension.

**Theorem 1.4 (Normalized projection gram).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.normalizedProjectionGram`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.normalizedProjectionGram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive reduced p/q below one, the actual nine finite projection outcomes yield a genuine real CPSD matrix with all six Gram conditions and every entry in [0,1].

**Theorem 1.5 (Gram quad continuous).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.gramQuadContinuous`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.gramQuadContinuous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All finite Gram quadratic forms with continuous coefficient vectors are continuous in both the parameter and matrix entries.

**Theorem 1.6 (Weighted continuous).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.weightedContinuous`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.weightedContinuous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal weighted recovery coefficient vector depends continuously on the parameter.

**Theorem 1.7 (Closed gram conditions).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.closedGramConditions`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.closedGramConditions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The joint parameter and Gram locus of all six literal Gram conditions is closed.

**Theorem 1.8 (Gram box compact).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.gramBoxCompact`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.gramBoxCompact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The box of matrices whose 81 real entries lie in [0,1] is compact in its actual matrix topology.

**Theorem 1.9 (Witness slice compact).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.witnessSliceCompact`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.witnessSliceCompact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the real CPSD cone were closed, the bounded physical parameter-and-matrix witness slice would be compact.

**Theorem 1.10 (Rational slice witness).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.rationalSliceWitness`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.rationalSliceWitness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every rational number strictly between zero and one lies in the parameter projection of the actual bounded witness slice, using its reduced numerator and denominator.

**Theorem 1.11 (Real cpsd9not closed).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdNonclosure.realCpsd9NotClosed`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdNonclosure.realCpsd9NotClosed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real order-nine CPSD cone is not closed: its hypothetical compact parameter image contains every interior rational parameter and therefore sqrt(2)/2, but no finite PSD Gram with an irrational parameter can exist.

## References

- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.closedGramConditions`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.gramBoxCompact`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.gramMembershipRational`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.gramQuadContinuous`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.normalizedProjectionGram`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.projectionProductBound`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.rationalSliceWitness`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.realCpsd9NotClosed`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.tracePsdProductNonneg`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.weightedContinuous`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdNonclosure.witnessSliceCompact`
- Dependency: [D5/S3/QuadraticForms/NineCpsdAssembly](NineCpsdAssembly.md)
- Dependency: [D5/S3/QuadraticForms/NineCpsdRecovery](NineCpsdRecovery.md)
