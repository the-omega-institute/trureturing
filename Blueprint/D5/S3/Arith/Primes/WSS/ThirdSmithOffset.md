# Actual harmonic pole offsets and the third Smith residual algebra

## Abstract

ThirdSmithOffset

The literal pole extraction uses the protected complementary harmonic index set, denominator and sum. The divided-difference array is an actual finite matrix, with arbitrary supplied offset coordinates and pole moments. The one-coordinate modification identities, inverse quadratic zero, local matrix reduction and two normalized Schur corrections, and evaluation-pullback rank are native. The paper-level full large-prime cell census, Cauchy evaluation surjectivity for the literal selected sets, global Smith counts, PNT budget and non-WSS density consequences are not claimed as native here.

**Theorem 1.1 (Offset matrix symmetry).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.offsetMatrix_symmetric`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.offsetMatrix_symmetric` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal divided-difference matrix with arbitrary prescribed diagonal is symmetric.

**Theorem 1.2 (Exact offset contact entry).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.offset_contact_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.offset_contact_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Injective offset coordinates give the product identity of each matrix entry with its coordinate difference, including the diagonal.

**Theorem 1.3 (Weighted kernel row identity).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.weighted_row_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.weighted_row_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication of the coordinate-weighted vector by the actual offset matrix equals coordinate times the original row result minus the contact determined by the two coefficient moments.

**Theorem 1.4 (Reflection energy vanishes).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reflection_energy_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reflection_energy_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An anti-invariant matrix under a finite permutation and an anti-invariant vector give zero quadratic energy when two is nonzero.

**Theorem 1.5 (Literal offset reversal).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.offset_reversal`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.offset_reversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Even pole values and odd offsets and signed diagonal imply the actual matrix changes sign under reversal.

**Theorem 1.6 (Weighted reflected energy vanishes).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.weighted_reflection_energy_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.weighted_reflection_energy_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An even input vector, odd offsets, even poles and odd diagonal give a coordinate-weighted vector with zero matrix energy.

**Theorem 1.7 (Null-vector shift preserves energy).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.energy_null_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.energy_null_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a symmetric matrix, shifting a vector by a multiple of a null vector, with the indicated sign, preserves quadratic energy.

**Theorem 1.8 (Explicit zero-energy solution after adding one offset).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.added_coordinate_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.added_coordinate_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual larger matrix has the stated contact vector as image of an explicit vector built from the old null; the solution has zero energy.

**Theorem 1.9 (Explicit zero-energy solution after deleting one offset).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.deleted_coordinate_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.deleted_coordinate_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector formed from the old null and the deleted offset is supported on the remaining coordinates and solves the contact equation with zero energy.

**Theorem 1.10 (Diagonal pullback rank).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.residual_diagonal_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.residual_diagonal_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A full-row-rank evaluation matrix pulls back a diagonal form with nonzero weights to a form of exactly the row dimension over the supplied field.

**Theorem 1.11 (Inverse quadratic weight from a zero-energy solution).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.inverse_weight_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.inverse_weight_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual left inverse sends the contact back to its solution, so the inverse quadratic weight vanishes.

**Theorem 1.12 (Added offset inverse weight vanishes).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.added_inverse_weight_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.added_inverse_weight_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an invertible actual enlarged offset matrix, the old null construction gives zero inverse quadratic weight.

**Theorem 1.13 (Deleted offset inverse weight vanishes).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.deleted_inverse_weight_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.deleted_inverse_weight_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an invertible actual restricted offset matrix, the old null construction gives zero inverse quadratic weight.

**Theorem 1.14 (Exact literal scaled harmonic decomposition).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literal_split`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literal_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected harmonic sum scaled by a prime power is the sum of its literal pole and regular contributions, using the actual index set and denominator.

**Theorem 1.15 (Local integrality of literal pole part).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literalPole_good_of_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literalPole_good_of_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound d times cutoff at most p squared and actual denominator positivity force a divisible denominator to be p times a positive p-unit; the pole sum is good in the protected local sense.

**Theorem 1.16 (Local integrality of regular part).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literalRegular_good`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literalRegular_good` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonpole denominator is a local unit; the scaled regular harmonic sum is good.

**Theorem 1.17 (Regular part reduces to zero).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literalRegular_cast_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literalRegular_cast_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At positive exponent the scaled regular contribution vanishes modulo the prime.

**Theorem 1.18 (Scaled harmonic sum reduces to literal poles).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literal_scaled_cast`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literal_scaled_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When its literal pole sum is locally integral, reduction of the actual protected scaled sum equals reduction of its pole part.

**Theorem 1.19 (Actual complementary difference reduces to poles).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.complementary_scaled_cast`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.complementary_scaled_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected complementary harmonic difference reduces after prime-power scaling to the difference of literal pole sums.

**Theorem 1.20 (Complementary pole difference locally integral under bound).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.complementaryPole_good_of_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.complementaryPole_good_of_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cutoff bound five times the node at most p squared supplies local integrality for both actual denominators.

**Theorem 1.21 (Actual complementary scaled reduction under cutoff bound).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.complementary_scaled_cast_of_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.complementary_scaled_cast_of_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive exponent, the same literal cutoff bound discharges the pole-integrality hypotheses in the actual complementary reduction.

**Theorem 1.22 (Local integrality preserved by matrix product).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.matrixGood_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.matrixGood_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite matrix multiplication of protected-good rational entries remains good.

**Theorem 1.23 (Reduction commutes with matrix product).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reduceMatrix_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reduceMatrix_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Entrywise prime reduction of good rational matrices commutes with actual matrix multiplication.

**Theorem 1.24 (Reduction commutes with subtraction).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reduceMatrix_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reduceMatrix_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Entrywise prime reduction commutes with subtraction of good rational matrices.

**Theorem 1.25 (Prime-scaled matrix reduces to zero).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reduceMatrix_prime_smul`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reduceMatrix_prime_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying a good rational matrix by the clearing prime gives zero after reduction.

**Theorem 1.26 (Local integrality preserved by subtraction).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.matrixGood_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.matrixGood_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtracting two good rational matrices preserves local integrality.

**Theorem 1.27 (Local integrality of prime-scaled matrix).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.matrixGood_prime_smul`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.matrixGood_prime_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A good rational matrix remains good after multiplication by the prime.

**Theorem 1.28 (Exact two normalized Schur corrections).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.twoSchur_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.twoSchur_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The concrete rational matrix expression with two differently scaled contact corrections simplifies after dividing by p squared to the first correction plus a prime times the second.

**Theorem 1.29 (Second scaled Schur correction disappears modulo p).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.twoSchur_reduction`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.twoSchur_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Good normalized inverse pivots and contact matrices imply the second Schur correction vanishes on reducing the p-squared-normalized residual; exact first correction remains.

**Theorem 1.30 (Actual companion pole offset matrix reduces entrywise).**

Lean statement: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.actualCompanionPoleOffset_reduce`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.actualCompanionPoleOffset_reduce` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational offset matrix built from the literal complementary pole sums and signed diagonal reduces to the corresponding finite-field matrix under the stated unit differences and local integrality hypotheses.

## References

- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.actualCompanionPoleOffset_reduce`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.added_coordinate_zero`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.added_inverse_weight_zero`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.complementaryPole_good_of_bound`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.complementary_scaled_cast`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.complementary_scaled_cast_of_bound`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.deleted_coordinate_zero`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.deleted_inverse_weight_zero`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.energy_null_shift`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.inverse_weight_zero`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literalPole_good_of_bound`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literalRegular_cast_zero`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literalRegular_good`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literal_scaled_cast`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.literal_split`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.matrixGood_mul`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.matrixGood_prime_smul`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.matrixGood_sub`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.offsetMatrix_symmetric`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.offset_contact_entry`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.offset_reversal`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reduceMatrix_mul`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reduceMatrix_prime_smul`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reduceMatrix_sub`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.reflection_energy_zero`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.residual_diagonal_rank`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.twoSchur_exact`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.twoSchur_reduction`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.weighted_reflection_energy_zero`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ThirdSmithOffset.weighted_row_identity`
- Dependency: [D5/S3/Arith/Primes/WSS/ComplementaryFieldRank](ComplementaryFieldRank.md)
