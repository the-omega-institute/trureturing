# Counting finite native words

## Abstract

The finite address experiment keeps all labelled words distinct. Its observed rows may agree even when its gate addresses differ.

**Theorem 1.1 (Restriction to a finite word).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.wordRow_restrict`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.wordRow_restrict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reading a position in a truncated gate stream gives the row computed from the inverse product of exactly the gates through that position. Later gates do not affect it.

**Theorem 1.2 (Counting measure on a row cylinder).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.nativeWordCount_eq_rowLaw`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.nativeWordCount_eq_rowLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number of length-n gate words that induce a specified row prefix, divided by the total of 64 to the power n, equals the conditional row-cylinder probability for any prescribed prior inverse frame.

**Theorem 1.3 (Multiplication of address counts).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.nativeWordCount_eq_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.nativeWordCount_eq_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each stay, measured from the preceding row or the given initial row, contributes a factor of 32. Each change contributes a factor of 16. Their product counts all compatible labelled gate words including the empty word.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.nativeWordCount_eq_product`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.nativeWordCount_eq_rowLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.wordRow_restrict`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw](NativeFrameLaw.md)
