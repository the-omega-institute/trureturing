# Constant-word trials at prefix-observable visits

## Abstract

Arbitrarily late visits observable from the row history support arbitrarily late successful constant-word trials.

**Theorem 1.1 (Constant words occur at arbitrarily late visits).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Trials.ae_constant_words_on_visits`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/Trials.ae_constant_words_on_visits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any prescribed previous row, a set of length-n prefixes for each natural n, a row selector on those prefixes, and a natural word length m, including zero. For almost every acting-row path, if its prefix is in the corresponding visit set at arbitrarily late n, then at arbitrarily late such n all m acting rows from coordinate n through n + m − 1 equal the row selected from that prefix. For m = 0 the word condition is vacuous.

For positive m, the specified word has a uniform conditional probability lower bound (1/4)ᵐ. Using visits on a residue class modulo the word length gives disjoint trials, and conditional Borel–Cantelli transfers infinitely many visits to infinitely many successes.

**Theorem 1.2 (Positive-band visits force upper squared radius one).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Trials.ae_limsup_radiusSq_eq_one_of_frequent_visits`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/Trials.ae_limsup_radiusSq_eq_one_of_frequent_visits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a prescribed previous row, a physical initial population q and a real threshold δ > 0. For almost every acting-row path, if its squared radius is at least δ at arbitrarily late times, its squared radius has upper limit one.

At a visit some coordinate is at least δ/3. It can be selected using the observed prefix, and the geometric deficit estimate gives a repetition length that works uniformly from that lower bound to any fixed target below one. Constant-word successes and physicality then give the upper limit.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Trials.ae_constant_words_on_visits`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Trials.ae_limsup_radiusSq_eq_one_of_frequent_visits`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/RepeatedRow](RepeatedRow.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw](RowLaw.md)
