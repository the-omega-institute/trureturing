# Width-four powers and continuations

## Abstract

The saturated source quotient for proper diagonal words of length four.

**Definition 1.1 (The saturated transfer).**

Lean statement: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer.quotient`

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer.quotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the source class order U, A, B, C the quotient rows are (1,0,0,0), (0,3,1,4), (0,1,1,2), and (0,2,1,3). The saturated flag excludes U for every word. The fixed point on U completes the quotient on all four class indices.

**Theorem 1.2 (Every power on a class readout).**

$$\forall v: \operatorname{Fin}\left(4\right) \to \operatorname{Int}, (\forall m: \operatorname{Nat}, (\forall p: \operatorname{Word}\left(3\right), (\operatorname{Matrix}.\operatorname{mulVec}\left((\operatorname{R})^{m}, (v \circ \operatorname{c}), p\right) = \operatorname{Matrix}.\operatorname{mulVec}\left((\operatorname{Q})^{m}, v, \operatorname{c}\left(p\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer.power_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be the existing saturated source classifier, R the proper-word transfer for both diagonals, and Q the saturated quotient. The imported width-four raw-successor theorem gives sixteen times each proper successor count as the corresponding saturated entry of M. Divide that exact equality by sixteen, apply the quotient-power theorem, and evaluate at the current word. This works also at exponent zero and for signed readouts.

**Theorem 1.3 (The source continuation at every shift).**

$$\forall m: \operatorname{Nat}, (\forall p: \operatorname{Word}\left(3\right), (\operatorname{continuation}\left(\operatorname{true}, (m+3), p\right) = 8 \operatorname{continuation}\left(\operatorname{true}, (m+2), p\right) - 11 \operatorname{continuation}\left(\operatorname{true}, (m+1), p\right) + 4 \operatorname{continuation}\left(\operatorname{true}, m, p\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer.continuation_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The powers on ones at exponents zero through three give (1,1,1,1), (1,8,4,6), (1,52,24,38), and (1,332,152,242). The last vector is eight times the third minus eleven times the second plus four times the first. Acting by the m-th power of Q proves the corresponding identity at every shift m. The power action on ones carries it to every proper word, where the existing continuation theorem identifies the actual diagonal tail count. The coefficients sum to one.

## References

- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer.continuation_recurrence`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer.power_action`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer.quotient`
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinActualTransfers](HardinActualTransfers.md)
- Dependency: [D5/S3/StatisticalMechanics/Potts/CrossedStripDefects/HardinA229530Strip](../../../StatisticalMechanics/Potts/CrossedStripDefects/HardinA229530Strip.md)
