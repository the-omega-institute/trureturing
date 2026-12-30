# Actual prime-reduced face defect and literal minor obstruction

## Abstract

CategoricalFacePrimeDefect

**Definition 1.1 (Actual prime-reduced free image rank).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.faceModRank`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.faceModRank` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Reduce the literal free-column matrix, determined by the original closed-box fibre, into the prime field and take the dimension of its image.

**Theorem 1.2 (Prime rank forces enough endpoint coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_prime_forced_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_prime_forced_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an onto integral row map, the literal actual forced count plus prime-reduced free rank is at least the original row rank. The integral target surjectivity descends to the prime field, and the split column images span it.

**Theorem 1.3 (Reduction cannot increase free image rank).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_mod_rank_le_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_mod_rank_le_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected actual free-image integer factorization through its integral basis bounds the rank after reduction by the integral free-image rank.

**Theorem 1.4 (Prime rank loss is bounded by actual forced excess).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_prime_excess`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_prime_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every prime, the difference between actual integral free-image rank and prime-reduced rank is at most the actual forced count minus free-span codimension, in natural-number arithmetic.

**Theorem 1.5 (Every prime-unit full panel uses sufficiently many forced columns).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_unit_minor_forced_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_unit_minor_forced_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A literal full panel whose determinant is not divisible by the given prime must contain enough forced coordinate occurrences to span the missing modular free-image directions. The selected free columns factor through the actual original free image.

**Theorem 1.6 (Each prime has an original prime-unit full panel).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_unit_minor_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_unit_minor_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each prescribed prime, the onto integral original matrix has a selected square panel of literal original columns whose determinant is not divisible by that prime. The proof extends the empty independent family to a basis of the prime-reduced actual column span.

**Theorem 1.7 (Too few forced columns implies prime divisibility).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_small_forced_minor_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_small_forced_minor_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every original full panel with too few actual forced-column occurrences has determinant divisible by the given prime. This is the native prime-rank obstruction; the Smith invariant-factor interpretation and sharp connected categorical torsion-group construction remain written mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_mod_rank_le_integral`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_prime_excess`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_face_prime_forced_bound`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_small_forced_minor_dvd`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_unit_minor_exists`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.actual_prime_unit_minor_forced_count`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFacePrimeDefect.faceModRank`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod](../CategoricalFaceDefectPeriod.md)
