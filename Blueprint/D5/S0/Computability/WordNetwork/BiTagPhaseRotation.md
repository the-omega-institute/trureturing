# Rotation of synchronized letters

## Abstract

Ordinary and extended letters rotate through their corresponding production rows.

**Theorem 1.1 (Rotate the first letter of any admitted synchronized prefix).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.synchronized_rotation`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.synchronized_rotation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ordinary encoding selects a row in the near letter section. The extended encoding crosses the nonempty action section to select the corresponding far row. Both rows write the same ordinary letter at the right edge. The even runs restore the production text, and the odd run brings the head back to the data boundary with the new even spacer.

**Theorem 1.2 (Reverse intercalated production rows).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.intercalate_rev`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.intercalate_rev` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reversing the intercalated word reverses the gap and each row as well as the order of the rows.

**Theorem 1.3 (Compose two divided production sections).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.dividers_join`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.dividers_join` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dividing the first list of rows over the divided second list is dividing their concatenation over the original suffix.

**Theorem 1.4 (Append a suffix to divided rows).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.dividers_append_suffix`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.dividers_append_suffix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Appending a suffix to the divided rows gives the same word as supplying it to the divider encoding.

**Theorem 1.5 (Concatenate even divider text).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.append`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Concatenating the two lists of green-run lengths gives the even-divider encoding of the joined text.

**Theorem 1.6 (Intercalate even divider text).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.intercalate`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.intercalate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the gap and each row admit the even green-run representation, the intercalated text admits that representation.

**Theorem 1.7 (Encode a reversed action rule by even runs).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.reverse_action_even`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.reverse_action_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reversed action rule admits the even green-run representation in both the one-letter and two-letter cases.

**Theorem 1.8 (Encode a reversed letter rule by even runs).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.reverse_letter_even`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.reverse_letter_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reversed letter rule admits the even green-run representation for every letter.

**Theorem 1.9 (Count separators in rows of even green runs).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.even_dividers_count`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.even_dividers_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is one separator per even green run, in addition to those in the suffix.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.append`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.dividers_append_suffix`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.dividers_join`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.even_dividers_count`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.intercalate`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.intercalate_rev`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.reverse_action_even`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.reverse_letter_even`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseRotation.synchronized_rotation`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint](BiTagPhaseIndexPrint.md)
- Dependency: [D5/S0/Computability/WordNetwork/TerminalOnlyObstruction](TerminalOnlyObstruction.md)
