# Explicit disjoint parity laws and separate readout cancellation

## Abstract

Parity-block ambiguity for actual controlled observations

**Theorem 1.1 (The even and odd parity halves are distinct disjoint probability laws).**

Lean statement: `D5/S3/Combinatorics/Probability/ParityBlockObservation.parity_laws_disjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ParityBlockObservation.parity_laws_disjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite binary factor cube with a specified factor, give even and odd assignments the respective mass two divided by the number of assignments. A single factor flip is an involution interchanging parity. Summing under this permutation gives equal total mass in the two halves; their combined mass is two. Hence the two nonnegative laws each have total mass one. Their supports are pointwise disjoint, and the zero assignment separates the two laws. This is a concrete signed trade, not a support rank assertion.

**Theorem 1.2 (Omitting a binary factor gives exact parity cancellation in every readout fibre).**

Lean statement: `D5/S3/Combinatorics/Probability/ParityBlockObservation.insensitive_push_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ParityBlockObservation.insensitive_push_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any readout map invariant under flipping one specified binary factor has equal pushforward arrays for the even and odd parity laws. The proof changes variables in the literal finite fibre sums by the flip permutation and uses the pointwise interchange of the two laws. Thus no approximation, equality of signatures alone or pre-assumed kernel membership is used.

**Theorem 1.3 (Every separate block-factor readout missing a factor has the same actual positive-horizon law).**

Lean statement: `D5/S3/Combinatorics/Probability/ParityBlockObservation.actual_block_menu_ambiguity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ParityBlockObservation.actual_block_menu_ambiguity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A block assignment maps each physical coordinate to a binary factor, and each controlled readout may be an arbitrary function of its selected factor values. If each readout has a factor absent from all of its selected coordinates, flipping that factor leaves the readout unchanged. The fibre cancellation theorem then gives equality of the pushes, and the actual controlled-meet equality criterion gives equality of the full separate positive-horizon observations. The omitted factor can differ between readouts. This is the constructive ambiguity direction for block parity trades. Arbitrary-menu minimum support and the classification of every minimal trade are separate written theorems, not claimed by this module.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/ParityBlockObservation.actual_block_menu_ambiguity`
- Truth anchor: `D5/S3/Combinatorics/Probability/ParityBlockObservation.insensitive_push_eq`
- Truth anchor: `D5/S3/Combinatorics/Probability/ParityBlockObservation.parity_laws_disjoint`
- Dependency: [D5/S3/Combinatorics/Probability/ControlledMeetObservation](ControlledMeetObservation.md)
