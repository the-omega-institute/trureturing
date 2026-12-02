# A capped Miller residue loop

## Abstract

A capped Miller residue loop

**Definition 1.1 (The bounded base search).**

Lean statement: `D5/S3/Arith/Miller/WordLoop.program`

*Formalization.* `D5/S3/Arith/Miller/WordLoop.program` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The fifty-five instructions contain a base loop at addresses zero through forty-two, a halt at forty-three, and a cap initializer at forty-four through fifty-three followed by a jump to seven. The initializer clamps before shifting and squaring, so the uncapped polynomial need not fit in a word. The base loop uses the modular-power and initial-one residue test.

**Definition 1.2 (The tested residue condition).**

Lean statement: `D5/S3/Arith/Miller/WordLoop.Pass`

*Formalization.* `D5/S3/Arith/Miller/WordLoop.Pass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A base a passes when a to the e modulo n equals one, or when one of its first k residues v to the power two to the j, for j from zero through k minus one and v equal to a to the e modulo n, equals n minus one modulo n. The starting residue is included at j equal to zero. The definition does not require n prime or e odd. In a strong Miller test, e is the odd part of n minus one and k is its two-adic valuation.

**Definition 1.3 (The entry registers).**

Lean statement: `D5/S3/Arith/Miller/WordLoop.Initialized`

*Formalization.* `D5/S3/Arith/Miller/WordLoop.Initialized` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entry counter is forty-four. Registers zero, one, two, three, four, six, eight, nine, eleven, twelve, thirteen and fourteen contain respectively one, n, e, one, two, two, n minus one, k, two, e, k and b. The saved exponent and comparison count support reloading after a successful base. Other memory cells and both tapes are arbitrary.

**Definition 1.4 (The preserved caller state).**

Lean statement: `D5/S3/Arith/Miller/WordLoop.Frame`

*Formalization.* `D5/S3/Arith/Miller/WordLoop.Frame` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both tapes and all cells outside two, three, four, five, seven, nine, ten, eleven and fourteen are preserved. Untouched cells need no word bound.

**Definition 1.5 (Complete success or the first failing base).**

Lean statement: `D5/S3/Arith/Miller/WordLoop.Outcome`

*Formalization.* `D5/S3/Arith/Miller/WordLoop.Outcome` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For the inclusive interval from a to B, acceptance gives flag one, counter B plus one, and a passing residue condition for every base. Rejection gives flag zero and a counter c in that interval; c fails and every earlier base in the interval passes. Thus the flag is binary and acceptance is equivalent to every base passing.

**Theorem 1.6 (Capped execution and its instruction bound).**

Lean statement: `D5/S3/Arith/Miller/WordLoop.capped_loop_runs`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Miller/WordLoop.capped_loop_runs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume n is at least three, n is strictly below two to the b, twice b is at most the word length w, e and k are strictly below two to the w, and the entry registers are initialized. Put M equal to the minimum of n and sixteen times the square of the sum of b and two; B equals M minus one and N equals M minus two. Put Q equal to nine times the binary size of e, plus four times the number of true bits of e, plus the maximum of five and eleven k. There is an actual run of T instructions ending at forty-three, clearing register two, satisfying the first-failure outcome on the interval from two to B, preserving the caller frame, and obeying T plus two at most N times the sum of Q and ten, plus eleven.

Induction on the remaining base interval composes actual successor states. Rejection costs one transition after its residue test, final success costs eight, and continuing success costs ten. The cap entry and its link contribute eleven transitions. Strict count and exponent bounds ensure that reloading preserves their values; the counter never exceeds n. The cap computation uses ten straight-line instructions and preserves every cell except fourteen.

This theorem begins with prepared registers and ends immediately before the halt. Complete primality testing additionally requires input and output code, exponent decomposition, a witness bound for composite numbers, and a simulation in a bit-cost model. No analytic zero-free statement or primality conclusion is asserted here.

## References

- Truth anchor: `D5/S3/Arith/Miller/WordLoop.Frame`
- Truth anchor: `D5/S3/Arith/Miller/WordLoop.Initialized`
- Truth anchor: `D5/S3/Arith/Miller/WordLoop.Outcome`
- Truth anchor: `D5/S3/Arith/Miller/WordLoop.Pass`
- Truth anchor: `D5/S3/Arith/Miller/WordLoop.capped_loop_runs`
- Truth anchor: `D5/S3/Arith/Miller/WordLoop.program`
- Dependency: [D5/S3/Arith/Miller/WordScan](WordScan.md)
