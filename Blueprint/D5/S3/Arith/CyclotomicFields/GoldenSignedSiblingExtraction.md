# Exact signed sibling coefficient and evaluation extraction

## Abstract

GoldenSignedSiblingExtraction

**Theorem 1.1 (Permuted literal signed refinement).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.permuted_weight_refinement`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.permuted_weight_refinement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected mod-five signed weight refinement is preserved under any supplied sibling permutation of Fin p. The construction of the actual Teichmüller orbit permutation remains written.

**Theorem 1.2 (Signed coarse coefficient equals the sum of the fine ones).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_coefficient_refinement`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_coefficient_refinement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the explicitly supplied cell residues, sibling permutations and tame factors, the literal coarse coefficient from the protected signed weight is exactly the sum of the corresponding literal fine coefficients.

**Theorem 1.3 (Prime-power coefficient at the sibling horizon).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.sibling_monomial_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.sibling_monomial_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient at p to the r in the shifted power of exponent a plus j times p to the r, for a below that horizon, is j in characteristic p. This uses the protected cyclotomic-power identity and is not a supplied Lucas congruence.

**Theorem 1.4 (Literal signed weighted sibling coefficient).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_lucas`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_lucas` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed sibling polynomial built from the actual protected weight and supplied finite coordinates has its coefficient at the coarse prime-power horizon equal to the weighted fine sibling moment. Actual characteristic-series and golden field attachment are written.

**Theorem 1.5 (Exact square-zero coarse evaluation correction).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_evaluation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_evaluation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the stated unit-power increment, square-zero and annihilation identities, the fine signed evaluation equals the actual coarse signed evaluation plus the increment times the weighted sibling moment. Both signed row constructions are literal and their equality uses the protected signed distribution law.

**Theorem 1.6 (Normalized prime-power finite evaluation).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_normalized_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_normalized_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the residue ring of modulus p to the r plus two, the fine evaluation differs from the coarse evaluation by p to the r plus one times the actual weighted sibling moment, given the explicit normalized prime-power increment. The original Fibonacci p-adic evaluation, actual Teichmüller coordinate input, analytic preparation, conductor and normality implications remain written, not conclusions of this native theorem.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.permuted_weight_refinement`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.sibling_monomial_coeff`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_coefficient_refinement`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_evaluation`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_lucas`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenSignedSiblingExtraction.signed_sibling_normalized_eval`
- Dependency: [D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment](GoldenAnalyticMoment.md)
- Dependency: [D5/S3/Arith/CyclotomicFields/GoldenMonogenicTower](GoldenMonogenicTower.md)
