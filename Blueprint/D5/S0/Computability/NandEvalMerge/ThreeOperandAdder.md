# Equivalence of two 64-bit three-operand adders

## Abstract

Truth-table evaluation and merging prove that the two generated netlists, the left-associated ripple form and the carry-save form produced by steps(64), agree on all 66 listed outputs under every input assignment.

The information-escape registration of outputs_equivalent is unfinished. Its realization, variation, sensitivity and dependence proofs compile, but the source binding is declared_unresolved with IE-C050 ClosedTruthReadout, incomplete_closure, rule E8.compiled_expression_depth. The verdict and the missing evidence are recorded in https://github.com/the-omega-institute/trureturing/issues/46070 under CLAUDE section 3.9. The linked issue does not validate the registration; the theorem itself is checked by the Lean kernel.

The inputs are 192 bits a_i, b_i, c_i for i from 0 to 63. Two NAND netlists are built to compute A+B+C. The left netlist is (A+B)+C, two ripple-carry rows of full adders. The right netlist is R+Q, where one row of full adders gives the bitwise sum R and the carry word Q, and a second row adds R and Q shifted by one place. Full adders use nine NAND gates and half adders five.

In slice i a half adder turns the two carries of each netlist into a two-bit carry, and a reference netlist builds a sum bit and a two-bit carry from R, Q and the previous reference carry. Two evaluation-merge calls follow: the left one on the cut a_i, b_i, c_i and the two left carries, the right one on the cut a_i, b_i, c_i, Q_(i-1) and the right carry, each merging its sum bit and two-bit carry with the reference. At i = 0 the cut is a_0, b_0, c_0. A kernel-checked example, not a registered theorem, counts 3,840 gate postings and 128 calls in steps(64), and outs(64) lists 66 output pairs: the 64 sum bits and the two top bits. Reading the two netlists as adders rests on the generator construction and is not a stated theorem.

**Theorem 1.1 (All 66 outputs agree).**

Lean statement: `D5/S0/Computability/NandEvalMerge/ThreeOperandAdder.outputs_equivalent`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/NandEvalMerge/ThreeOperandAdder.outputs_equivalent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Running steps(64) under the single-write rule from the initial table with 192 inputs returns a state s. The list outs(64) has 66 pairs, the two wires of each pair are in one class of s, and they have equal values under every input assignment.

The Lean kernel evaluates the run and the class comparison of the 66 pairs. Soundness of the single-write rule, applied to the initial table, turns equal classes into equal values for all 2^192 input assignments.

## References

- Truth anchor: `D5/S0/Computability/NandEvalMerge/ThreeOperandAdder.outputs_equivalent`
- Dependency: [D5/S0/Computability/NandEvalMerge/Kernel](Kernel.md)
