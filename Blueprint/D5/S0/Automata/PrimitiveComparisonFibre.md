# Exact period-slice comparison fibres

## Abstract

PrimitiveComparisonFibre

This module formalizes the period-factorization and fixed-content comparison pullback used in the written primitive comparison-fibre theorem. The full weighted component and divisor-Mobius counting formula remains separate.

**Theorem 1.1 (Canonical block section).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.residue_section`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.residue_section` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reducing a position in the first block leaves its residue unchanged.

**Theorem 1.2 (Recover a repeated root).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.first_repeat`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.first_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first block of a repeated word equals its original designated root.

**Theorem 1.3 (Reconstruct a factored word).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.repeat_first`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.repeat_first` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A word constant on residue fibres is exactly the repetition of its first block.

**Theorem 1.4 (Literal repeats factor through).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.factors_repeat`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.factors_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Repeated words satisfy the canonical residue-factorization condition.

**Theorem 1.5 (Residue-fibre equality criterion).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.factors_iff_const`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.factors_iff_const` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Factoring through the first block is equivalent to every pair with equal residue having equal labels.

**Theorem 1.6 (Unique root in a period fibre).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.factors_iff_unique_root`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.factors_iff_unique_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A factored table determines one and only one root word.

**Theorem 1.7 (Translation period of a literal repeat).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.repeat_shiftPeriod`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.repeat_shiftPeriod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual cyclic extension of a repeated block has the translation period of that block in CyclicBoundedCut.

**Theorem 1.8 (Exact translation-period factorization).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.factors_iff_shiftPeriod`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.factors_iff_shiftPeriod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual translation period of the natural-indexed cyclic extension is equivalent to factoring through residues. This ties the period-slice count directly to the cyclic word period predicate.

**Definition 1.9 (Residue and repetition index equivalence).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.splitIndex`

*Formalization.* `D5/S0/Automata/PrimitiveComparisonFibre.splitIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Euclidean quotient and residue give a bijection of actual positions with block residue and copy index.

**Definition 1.10 (Position fibre equivalence for one label).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.labelFibreEquiv`

*Formalization.* `D5/S0/Automata/PrimitiveComparisonFibre.labelFibreEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positions with a given designated label are the corresponding root positions times all repetition indices.

**Theorem 1.11 (Exact content scaling).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.labelCount_repeat`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.labelCount_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every designated label frequency is multiplied by the repetition factor.

**Theorem 1.12 (Exact graph comparison pullback).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.signature_repeat`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.signature_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All pair comparison bits persist after reducing both endpoints, including loops and repeated edges.

**Definition 1.13 (Root comparison fibre equivalence).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.periodFibreEquiv`

*Formalization.* `D5/S0/Automata/PrimitiveComparisonFibre.periodFibreEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual factored fixed-content signature fibre is in bijection with the fixed-content root fibre on projected comparison edges.

**Theorem 1.14 (Exact period-slice fibre cardinality).**

Lean statement: `D5/S0/Automata/PrimitiveComparisonFibre.periodFibre_card`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PrimitiveComparisonFibre.periodFibre_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two actual finite fibres have exactly the same cardinality; this is a period-slice supplier for the written divisor inversion.

## References

- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.factors_iff_const`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.factors_iff_shiftPeriod`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.factors_iff_unique_root`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.factors_repeat`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.first_repeat`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.labelCount_repeat`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.labelFibreEquiv`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.periodFibreEquiv`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.periodFibre_card`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.repeat_first`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.repeat_shiftPeriod`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.residue_section`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.signature_repeat`
- Truth anchor: `D5/S0/Automata/PrimitiveComparisonFibre.splitIndex`
- Dependency: [D5/S0/Automata/CyclicBoundedCut](CyclicBoundedCut.md)
