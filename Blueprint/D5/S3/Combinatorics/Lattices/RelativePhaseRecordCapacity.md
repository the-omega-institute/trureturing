# Counting records in three lattice directions

## Abstract

Relative phase record capacity

The repeated-loop internal reference is described in https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7394540935. The arbitrary-word mask model, the finite-image definition, and the first five theorems are supplied in https://github.com/the-omega-institute/trureturing-requests/issues/1391. For interior arc parameters, a common phase across factors, and a phase difference whose ratio to a full turn is irrational, that protocol identifies two words' rotation-invariant final density operators exactly when their two relative integer counts agree. A zero column contributes no active slot. Replacing a nonzero column by its negative translates the attainable record set and preserves its cardinality. The theorems below give the arithmetic of the normalized unsigned record set. The final theorem assembles the three explicit attainments for every active total.

**Definition 1.1 (The relative integer records).**

Lean statement: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.records`

*Formalization.* `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.records` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural multiplicities a, b, c, take all triples of integers with 0 ≤ i ≤ a, 0 ≤ j ≤ b, and 0 ≤ k ≤ c. The record of a triple is (i+k, j+k). The finite set contains each record once, even if several triples give it.

**Theorem 1.2 (Exact cardinality).**

Lean statement: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.record_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.record_count` (`✓ std3`). ∎

*Citation.* Federico Ardila, Matthias Beck, Jodi McWhirter (2020). *The Arithmetic of Coxeter Permutahedra*. DOI: [10.48550/arXiv.2004.02952](https://doi.org/10.48550/arXiv.2004.02952). URL: <https://arxiv.org/abs/2004.02952>.

*Commentary.*

The number of records is 1+a+b+c+ab+ac+bc. A pair of natural numbers (x,y) is a record exactly when x≤a+c, y≤b+c, x≤a+y, and y≤b+x. To recover a triple from a pair satisfying these inequalities, take k as the minimum of c, x, and y, then set i=x−k and j=y−k. The records split into three disjoint sets. The least coordinate is at least c in a rectangle of size (a+1)(b+1). If x<c and x≤y, the difference y−x has b+1 possible values. If y<c and y<x, the positive difference x−y has a possible values. The three sizes are (a+1)(b+1), c(b+1), and ca. The same reconstruction identifies the finite image with all integer points of the real zonotope. Its cardinality is also the three-direction specialization of Stanley's formula in Ardila, Beck and McWhirter, Proposition 2.1.

**Theorem 1.3 (Capacity at fixed total multiplicity).**

Lean statement: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.balanced_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.balanced_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put m=a+b+c. The count is at most 1+m+⌊m²/3⌋. The difference between m² and 3(ab+ac+bc) is half the sum of the three squared pairwise differences of the multiplicities. It is nonnegative, so the integer ab+ac+bc is at most ⌊m²/3⌋.

**Theorem 1.4 (Sharpness at total 3k).**

Lean statement: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.attain_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.attain_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural k, use the triple (k,k,k). The pairwise product sum is 3k², which equals (3k)² divided by three.

**Theorem 1.5 (Sharpness at total 3k+1).**

Lean statement: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.attain_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.attain_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural k, use the triple (k,k,k+1). Its pairwise product sum is 3k²+2k. The square of 3k+1 is three times that sum plus one, so the sum is exactly ⌊(3k+1)²/3⌋.

**Theorem 1.6 (Sharpness at total 3k+2).**

Lean statement: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.attain_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.attain_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural k, use the triple (k,k+1,k+1). Its pairwise product sum is 3k²+4k+1. The square of 3k+2 is three times that sum plus one, so the sum is exactly ⌊(3k+2)²/3⌋.

**Theorem 1.7 (A maximizing triple for every total).**

Lean statement: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.exists_attain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.exists_attain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any natural total m, take k=⌊m/3⌋ and increase zero, one, or two of the three entries of (k,k,k) according to the remainder. The resulting triple has sum m and realizes exactly 1+m+⌊m²/3⌋ records. The construction includes m=0, where the only record is (0,0).

## References

- Truth anchor: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.attain_one`
- Truth anchor: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.attain_two`
- Truth anchor: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.attain_zero`
- Truth anchor: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.balanced_bound`
- Truth anchor: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.exists_attain`
- Truth anchor: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.record_count`
- Truth anchor: `D5/S3/Combinatorics/Lattices/RelativePhaseRecordCapacity.records`
