# Binary digits read with odd multiples of the powers of two

## Abstract

Multiplying the binary digit weights by odd numbers and adding an offset changes neither which triples of words respect the digitwise heap operation nor how often a sample does.

A word consists of low digits u₀, u₁, … and a highest digit b. For a width m, integer multipliers a, an integer offset c and a Boolean function f of the low digits, the word is read as c + Σ 2^i (2aᵢ + 1) uᵢ + 2^m (b xor f(u)), where i runs through the numbers below m.

The statement agrees(m, a, c, f; x, y, z) says that 2^(m + 1) divides the difference between the sum of the readings of x and z and the sum of the readings of y and of the digitwise x xor y xor z. The number count(m, a, c, f; S) counts the entries (x, y, z) of the list S for which this holds.

The function f may depend on all low digits. A function of the first m digits is a function that ignores the others.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The triples of agreement do not depend on the weights).**

$${(\forall m, a, c, f, x, y, z, \operatorname{agrees}\left(m, a, c, f, x, y, z\right) \Leftrightarrow \operatorname{agrees}\left(m, 0, 0, f, x, y, z\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/OddWeightDigits.agreement_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the right all multipliers and the offset are zero, so the weights are the powers 2^i. The width m may be zero.

This is Omega.WeightedDigits.switch_agrees_iff.

**Theorem 1.2 (The number of agreements in a sample).**

$${(\forall m, a, c, f, x, y, z, \operatorname{test}\left(m, a, c, f, x, y, z\right) = true \Leftrightarrow \operatorname{agrees}\left(m, a, c, f, x, y, z\right))} \land {(\forall m, a, c, f, S, \operatorname{count}\left(m, a, c, f, S\right) = \operatorname{count}\left(m, 0, 0, f, S\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/OddWeightDigits.score_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause says that the Boolean test used for counting decides the agreement. The list S may be empty, and a triple that occurs several times is counted as often.

The clauses are Omega.WeightedDigits.switchTest_iff and switchScore_eq.

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/OddWeightDigits.agreement_iff`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/OddWeightDigits.score_eq`
