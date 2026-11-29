# A framed binary modular-power block

## Abstract

A framed binary modular-power block

**Definition 1.1 (The instruction block).**

Lean statement: `D5/S3/Arith/Miller/WordPower.code`

*Formalization.* `D5/S3/Arith/Miller/WordPower.code` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The thirteen-instruction block runs binary modular exponentiation. The loop starts at address seven and exits to address twenty. A caller may append any continuation and place any seven instructions before the block. The arithmetic is the word RAM with values and register addresses reduced modulo two to the word length, and natural-number program addresses. Subtraction is truncated at zero.

**Definition 1.2 (Entry registers).**

Lean statement: `D5/S3/Arith/Miller/WordPower.Ready`

*Formalization.* `D5/S3/Arith/Miller/WordPower.Ready` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Ready(n,e,y,x,s) means that the program counter of s is seven, and registers zero, one, two, three, four and six contain one, n, e, y, x and two, respectively. The other registers and both tapes are arbitrary.

**Definition 1.3 (Preserved caller state).**

Lean statement: `D5/S3/Arith/Miller/WordPower.Frame`

*Formalization.* `D5/S3/Arith/Miller/WordPower.Frame` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Frame(s,f) says that f has the same input tape, output tape and memory as s outside registers two, three, four, five and seven. These five registers are the exponent, accumulator, current base and two temporaries.

**Theorem 1.4 (Composition of successful execution segments).**

Lean statement: `D5/S3/Arith/Miller/WordPower.run_add`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Miller/WordPower.run_add` (`✓ std3`). ∎

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

Running a plus b transitions is running a transitions and then, if that segment succeeds, running b more transitions from the resulting state. This identity also retains early termination as none. It adapts the run_add theorem in Lax13Proofs/Machine.lean.

**Theorem 1.5 (Exact execution and preservation).**

Lean statement: `D5/S3/Arith/Miller/WordPower.block_runs`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Miller/WordPower.block_runs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every prefix of length seven, continuation, word length w, modulus n at least two, exponent e below two to the w, and y,x below n, assume w is at least twice the binary size of n and Ready(n,e,y,x,s). Then the machine executes exactly 9 size(e) + 4 countTrue(bits(e)) + 1 instructions to a state f whose program counter is twenty, whose exponent register is zero and whose accumulator is y times x to the e modulo n. Frame(s,f) holds. Binary size and the number of one bits are both zero at exponent zero.

Each positive-exponent iteration costs nine instructions, with four additional instructions for a one bit. Both unreduced products are below n squared, which fits in the chosen word. The quotient times the modulus is at most the original product, so the three-instruction remainder operation is exact. The final zero-exponent jump costs one instruction. The final state is poised at the continuation address.

This is an unconditional machine execution theorem for the modular-power block. It supplies neither the remaining Miller residue scan and base loop nor a primality characterization or the native runtime of a Lean function.

## References

- Truth anchor: `D5/S3/Arith/Miller/WordPower.Frame`
- Truth anchor: `D5/S3/Arith/Miller/WordPower.Ready`
- Truth anchor: `D5/S3/Arith/Miller/WordPower.block_runs`
- Truth anchor: `D5/S3/Arith/Miller/WordPower.code`
- Truth anchor: `D5/S3/Arith/Miller/WordPower.run_add`
- Dependency: [D5/S0/Computability/WordRam/Machine](../../../S0/Computability/WordRam/Machine.md)
