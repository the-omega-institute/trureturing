# Complementary split and inert interval identities

## Abstract

Literal interval transport and alternating-harmonic rank bounds for the complementary WSS determinant.

**Definition 1.1 (Literal parity-restricted rational endpoint interval).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.band`

*Formalization.* `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.band` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite integer interval with rational strict endpoints and parity constraint, contained in the specified integer bounding box.

**Theorem 1.2 (Exact affine shift of a finite sum).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.band_shift_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.band_shift_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shifted integer interval has shifted rational endpoints and shifted parity; the explicit finite bijection preserves the sum.

**Theorem 1.3 (Exact O-sum telescoping).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.boundary_telescopes`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.boundary_telescopes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The interior reciprocal-power harmonic sum and the right-minus-left boundary terms give the literal shifted O-sum for both odd and even powers.

**Theorem 1.4 (Boundary affine transport to the actual complementary harmonic sum).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.affine_boundary_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.affine_boundary_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer affine bijection accounts for center, parity, sign and field residue; every boundary term is the actual finite-field harmonic reciprocal power.

**Theorem 1.5 (Actual beta boundary).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.actual_beta_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.actual_beta_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For p at least seven prime, the one-third boundary is the same-parity beta sum.

**Theorem 1.6 (Actual split alpha-prime boundary).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.actual_split_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.actual_split_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three-fifths endpoint in the split class is the opposite-parity two-fifths harmonic sum.

**Theorem 1.7 (Actual inert alpha-prime boundary).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.actual_inert_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.actual_inert_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The one-fifth endpoint in the inert class is the opposite-parity two-fifths harmonic sum.

**Theorem 1.8 (Split-prime exact residual identity).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.split_boundary_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.split_boundary_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal even split interval gives the negative companion field difference plus the parity harmonic correction, with all admissibility conditions proved.

**Theorem 1.9 (Inert-prime exact residual identity).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.inert_boundary_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.inert_boundary_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal even inert interval gives the positive companion field difference plus the parity harmonic correction, with all admissibility conditions proved.

**Definition 1.10 (Alternating harmonic null premise).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.alternatingNull`

*Formalization.* `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.alternatingNull` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The even and odd first-power harmonic sums coincide. In the density argument the implication from the WSS property is the cited Nishibuchi Lemma 2.1 / Sun-Williams identity, not a native proof here.

**Theorem 1.11 (Split rank bound from alternating harmonic null).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.split_rank_alternating`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.split_rank_alternating` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite split-admissible label set, the reduction of the actual rational companion matrix has rank at most the literal even interval cardinality, assuming only the explicit alternating harmonic null.

**Theorem 1.12 (Inert rank bound from alternating harmonic null).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.inert_rank_alternating`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.inert_rank_alternating` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite inert-admissible label set, the reduction of the actual rational companion matrix has rank at most the literal even interval cardinality, assuming only the explicit alternating harmonic null. The density and prime-counting argument is written-level.

**Theorem 1.13 (Actual rational matrix entry has unit denominator).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.good_companion`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.good_companion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal reduced rational entry has prime-unit denominator under the admissibility units and gap condition.

**Theorem 1.14 (Actual integral diagonal scaling preserves the rank upper bound).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.scaled_rank_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.scaled_rank_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If an integer matrix is the exact two-sided integer diagonal scaling of the rational companion matrix, its reduction is the corresponding field diagonal product. Singular diagonal weights cannot increase rank.

## References

- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.actual_beta_boundary`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.actual_inert_boundary`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.actual_split_boundary`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.affine_boundary_sum`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.alternatingNull`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.band`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.band_shift_sum`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.boundary_telescopes`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.good_companion`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.inert_boundary_identity`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.inert_rank_alternating`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.scaled_rank_bound`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.split_boundary_identity`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryIntervals.split_rank_alternating`
- Dependency: [D5/S3/Arith/Primes/WSS/ComplementaryFieldRank](ComplementaryFieldRank.md)
