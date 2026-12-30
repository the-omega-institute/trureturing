# Tribonacci p-adic valuation certificates at 163 and 2621

## Abstract

Exact finite arithmetic for the p=163 and p=2621 Tribonacci valuation cases

The published 2024 paper of Bilu, Luca, Nieuwveld, Ouaknine and Worrell (DOI 10.1090/mcom/3893, Section 9) explicitly leaves these two prime cases out of its established valuation results. This module verifies the finite arithmetic inputs using the protected Tribonacci recurrence. The full infinitely quantified p-adic interpolation, Hensel existence, twisted rational-zero exclusion, and exact valuation formula arguments remain separately written proofs; they are not kernel-verified by this finite module. No general first refutation of the conjecture is claimed.

**Theorem 1.1 (Prime 163).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.prime163`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.prime163` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal natural number 163 is prime.

**Theorem 1.2 (Prime 2621).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.prime2621`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.prime2621` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal natural number 2621 is prime.

**Theorem 1.3 (Literal protected Tribonacci comparison).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.state_eq_protected`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.state_eq_protected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural modulus m and index n, the three entries of the finite modular iteration are the exact protected Tribonacci values T(n), T(n+1), T(n+2) reduced modulo m. The proof uses the actual Names recurrence.

**Theorem 1.4 (Actual companion step comparison).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.cast_step`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.cast_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Casting the three modular natural entries to ZMod m identifies their next step with the literal three-by-three companion matrix action.

**Theorem 1.5 (The actual companion powers).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.cast_from`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.cast_from` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every initial triple and nonnegative time n, casting its n-fold modular iterate equals multiplication of the original cast triple by the literal companion matrix to power n.

**Theorem 1.6 (Indexed exact replay).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.indexed_iterate`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.indexed_iterate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The n-fold indexed step contains literal index n and the actual modular Tribonacci triple.

**Theorem 1.7 (Chart membership corresponds to actual zero residues).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.mem_zeroCharts`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.mem_zeroCharts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A chart index belongs to the explicit filtered finite list exactly when it is below the enumeration bound and the actual protected Tribonacci residue is zero.

**Theorem 1.8 (Complete 163 residue-chart census).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.charts163`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.charts163` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact zero-chart list in modulus 163 across 162 indices is 0,37,50,53,54,91,104,107,108,145,158,161.

**Theorem 1.9 (Complete 2621 residue-chart census).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.charts2621`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.charts2621` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact zero-chart list in modulus 2621 across 2620 indices is 0,1745,1747,2603,2616,2619.

**Theorem 1.10 (Complete actual Tribonacci zero chart criterion at 163).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.tribonacci163_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.tribonacci163_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every i below 162, T(i) reduces to zero modulo 163 exactly at the twelve listed indices, not just a numerical test of selected charts.

**Theorem 1.11 (Complete actual Tribonacci zero chart criterion at 2621).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.tribonacci2621_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.tribonacci2621_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every i below 2620, T(i) reduces to zero modulo 2621 exactly at the six listed indices.

**Theorem 1.12 (Exact order-three scalar).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.scalar54_order3`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.scalar54_order3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In ZMod 163, 58 cubed equals one and 58 is not itself one.

**Theorem 1.13 (Exact 54-step column panel at 163).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.scalar54_state_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.scalar54_state_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of the three coordinate seed vectors is sent by the modular iteration of length 54 to 58 times itself.

**Theorem 1.14 (Exact 2620-step column panel at 2621).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.matrix_state_columns2621`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.matrix_state_columns2621` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each coordinate seed vector returns to itself after 2620 modular steps.

**Theorem 1.15 (Companion matrix reconstruction).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.matrix_eq_from_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.matrix_eq_from_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three independently iterated coordinate seeds determine the columns of the actual companion power.

**Theorem 1.16 (Literal scalar companion identity).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.companion163_scalar`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.companion163_scalar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual companion matrix over ZMod 163 raised to 54 equals the scalar diagonal matrix with diagonal entries 58.

**Theorem 1.17 (Literal companion return at 163).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.companion163_period`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.companion163_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual companion matrix over ZMod 163 raised to 162 equals the identity.

**Theorem 1.18 (Literal companion return at 2621).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.companion2621_period`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.companion2621_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual companion matrix over ZMod 2621 raised to 2620 equals the identity.

**Theorem 1.19 (Proper prime-divisor period exclusions at 2621).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.period2621_minimal_checks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.period2621_minimal_checks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected seed modular state does not return after 1310, 524, or 20 steps, the proper prime-divisor candidates of 2620.

**Theorem 1.20 (Proper prime-divisor period exclusions at 163).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.period163_minimal_checks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.period163_minimal_checks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected seed modular state does not return after either 81 or 54 steps.

**Theorem 1.21 (Literal finite-difference slope arithmetic).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.slopeResidue_eq_protected`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.slopeResidue_eq_protected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact modular slope residue matches the indicated finite difference of protected Tribonacci values modulo p squared, then divided by p.

**Theorem 1.22 (Exact 163 unit-slope panel).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.slopes163`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.slopes163` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the zero-chart order, the finite-difference slope residues are 110,151,151,87,23,119,119,156,30,56,56,83.

**Theorem 1.23 (Exact 2621 slope panel).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.slopes2621`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.slopes2621` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the zero-chart order, the finite-difference slope residues are 0,1576,1045,1823,728,364.

**Theorem 1.24 (Exact exceptional chart samples).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_samples`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_samples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The modular step computation gives residues 2960815271 and 15855131428 at the indices 2620 and 5240 modulo 2621 cubed.

**Theorem 1.25 (Actual protected exceptional chart samples).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_protected_samples`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_protected_samples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected Tribonacci values at indices 2620 and 5240 modulo the cube of 2621 give the two exact samples.

**Theorem 1.26 (Exact normalized difference coefficients).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first sample equals 431 times 2621 squared; the second finite difference is 1446 times 2621 squared.

**Theorem 1.27 (Exact exceptional simple reduction and index).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_simple_root`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_simple_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reduction polynomial has root 2016 modulo 2621 with displayed derivative residue 292; multiplying the root residue by 2620 gives index residue 605.

**Theorem 1.28 (Exact exclusion of the known rational index residues).**

Lean statement: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_excludes_rational_index`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_excludes_rational_index` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Index residue 605 differs modulo 2621 from 0, minus one, minus four, minus seventeen, one third and minus five thirds, with denominators cleared. The published rational-zero classification and Hensel interpolation arguments remain paper-level, not kernel formalized here.

## References

- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.cast_from`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.cast_step`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.charts163`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.charts2621`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.companion163_period`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.companion163_scalar`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.companion2621_period`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.indexed_iterate`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.matrix_eq_from_columns`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.matrix_state_columns2621`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.mem_zeroCharts`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.period163_minimal_checks`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.period2621_minimal_checks`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.prime163`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.prime2621`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_coefficients`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_excludes_rational_index`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_protected_samples`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_samples`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.quadratic2621_simple_root`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.scalar54_order3`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.scalar54_state_columns`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.slopeResidue_eq_protected`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.slopes163`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.slopes2621`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.state_eq_protected`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.tribonacci163_zero_iff`
- Truth anchor: `D5/S3/Arith/LocalDold/TribonacciValuationCertificates.tribonacci2621_zero_iff`
- Dependency: [D5/S0/Tower/Tribonacci/Names](../../../S0/Tower/Tribonacci/Names.md)
