# Low halves on ordinary inputs

## Abstract

The low halves of fixed expressions on ordinary inputs admit exact affine normal forms.

**Theorem 1.1 (Composition gives constants and single-variable affine functions).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift.comp_only_shift_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift.comp_only_shift_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An ordinary input has zero multiplier. In a composition-only term, a left operand containing a variable has zero multiplier and erases the contribution of the right operand. Otherwise the fixed left operand acts affinely on the right operand. The same variable supplies all three axes. A single composition realizes any such affine function. With no variables only constants occur.

**Theorem 1.2 (Composition and XOR give all coordinatewise affine sums).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift.xor_shift_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift.xor_shift_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The multiplier of each subexpression is fixed on ordinary inputs. Composition distributes this multiplier through the affine sum of the right operand and adds the shift of the left operand. XOR adds the coefficients for repeated occurrences of each variable. Two copies of the same input cancel under XOR. To realize a prescribed sum, compose a literal with each input and XOR the results with the constant term. An empty sum gives just this constant. The XOR of two distinct inputs changes when either input alone changes, so composition alone cannot realize it.

**Theorem 1.3 (Ordinary Boolean NAND has a different four-corner sum).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift.no_data_nand`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift.no_data_nand` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use zero and twenty-one as the two Boolean input words. In the order both zero, only the second true, only the first true, both true, NAND requires low halves 21, 21, 21, 0. Their XOR is 21. Every fixed term has an affine low half with four-corner XOR zero, so none can match all four low halves.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift.comp_only_shift_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift.no_data_nand`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift.xor_shift_iff`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AffineTerm](AffineTerm.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffineCharts](FiniteAffineCharts.md)
