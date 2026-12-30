# All positive natural indices at the unresolved prime 163

## Abstract

Exact elementary 163-adic valuation for the protected Tribonacci sequence

Bilu, Luca, Nieuwveld, Ouaknine and Worrell, Mathematics of Computation 93 (2024), 1333-1353, DOI 10.1090/mcom/3893, Section 9, leave the prime 163 case undecided. In contrast to the finite p-adic interpolation inputs, this module proves the complete valuation identity for each positive natural index of the actual protected recurrence. An exact scalar binomial argument on the literal integer companion removes the need for analytic interpolation. The all-integer paper proof remains separate where no protected negative-index Tribonacci sequence is available. This is one specific-prime resolution, not a proof of the general conjecture.

**Theorem 1.1 (The exact integer companion step).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.istep_action`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.istep_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer triple, the integer recurrence step is exactly multiplication by the literal 3 by 3 companion.

**Theorem 1.2 (The exact integer companion powers).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.istate_action`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.istate_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The n-fold integer triple step equals actual matrix multiplication by the companion power, without assuming a p-adic analytic interpolation.

**Theorem 1.3 (The protected nonnegative Tribonacci state).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.istate_protected`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.istate_protected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual natural Tribonacci recurrence from initial 0,1,1 equals the integer triple iteration at every nonnegative index.

**Theorem 1.4 (Actual natural Tribonacci values).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.protected_companion`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.protected_companion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first coordinate of the literal integer companion power applied to the initial seed is exactly the protected natural-index Tribonacci value.

**Theorem 1.5 (Literal integer 54-step decomposition).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.companion54_integer`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.companion54_integer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete integer companion matrix raised to 54 equals 163 times the explicit integer matrix E163 plus 58 times the identity matrix. All three exact columns are computed, not merely their reduction.

**Theorem 1.6 (Four finite shifted seeds and unit slopes).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.anchorSeed_checks`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.anchorSeed_checks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Offsets 0,1,4,17 have respective integer triples (0,1,1),(0,0,1),(0,-1,1),(0,56,-47), all first coordinate zero. Applying the companion as many times as the offset gives the original seed. The first coordinate of E163 applied to each is a unit modulo 163.

**Theorem 1.7 (The exact shifted-state bridge).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.anchorSeed_action`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.anchorSeed_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each of the four permitted offsets, multiplication of its integer seed by the corresponding companion power returns the actual initial seed; these are finite shifts, not a separate claimed native integer sequence.

**Theorem 1.8 (Exact valuation on each of the four residue classes).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.anchored_exact_valuation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.anchored_exact_valuation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive natural n and permitted offset d with 54 dividing n+d, the 163-adic valuation of the actual protected Tribonacci is one plus the 163-adic valuation of n+d. The commuting scalar-plus-matrix binomial expansion has zero constant-coordinate term; its first term has exact valuation, and every higher term has strictly greater valuation by the exact binomial coefficient relation.

**Theorem 1.9 (Actual finite modular period).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.periodic163`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.periodic163` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The modular companion recurrence from its literal seed has period 162 modulo 163, on all natural indices.

**Theorem 1.10 (Exact modular zero classification).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_zero_iff_offset`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_zero_iff_offset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every natural index, the protected Tribonacci value is divisible by 163 precisely on the four offset classes modulo 54. This follows from the complete prior finite zero-chart census and the actual modular period.

**Theorem 1.11 (Exact zero valuation away from all four classes).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_other_charts`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_other_charts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If none of the four permitted offsets makes n+d divisible by 54, the actual natural Tribonacci value has 163-adic valuation zero.

**Theorem 1.12 (Complete exact valuation formula for every positive natural index).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_exact_valuation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_exact_valuation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive natural n, valuation at 163 is one plus valuation of n, n+1, n+4, or n+17 on the respective four congruence classes modulo 54, and zero otherwise. Thus the original integer-center valuation question is settled for the native positive-natural sequence at this prime. The separate paper proof covers all integer indices with extended valuation at zero; this Lean endpoint does not claim a native negative-index extension.

**Theorem 1.13 (The actual zero index).**

Lean statement: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_zero_at_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_zero_at_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual protected Tribonacci value at index zero is zero. This endpoint separates the extended valuation used in the paper from Lean padicValNat's convention at zero.

## References

- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.anchorSeed_action`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.anchorSeed_checks`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.anchored_exact_valuation`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.companion54_integer`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.istate_action`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.istate_protected`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.istep_action`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.periodic163`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.protected_companion`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_exact_valuation`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_other_charts`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_zero_at_zero`
- Truth anchor: `D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.tribonacci163_zero_iff_offset`
- Dependency: [D5/S3/Arith/LocalDold/TribonacciValuationCertificates](TribonacciValuationCertificates.md)
