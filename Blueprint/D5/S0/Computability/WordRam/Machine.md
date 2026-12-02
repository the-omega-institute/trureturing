# The word RAM

## Abstract

The word RAM

**Definition 1.1 (Instructions).**

Lean statement: `D5/S0/Computability/WordRam/Machine.Instr`

*Formalization.* `D5/S0/Computability/WordRam/Machine.Instr` (`✓ std3`).

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

Instructions set, load and store words; perform arithmetic and bitwise operations; jump; read or write a tape; or halt. Register operands are reduced modulo two to the word length. Jump targets are natural program addresses.

**Definition 1.2 (Programs).**

Lean statement: `D5/S0/Computability/WordRam/Machine.Program`

*Formalization.* `D5/S0/Computability/WordRam/Machine.Program` (`✓ std3`).

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

A program is a finite list of instructions, numbered from zero.

**Definition 1.3 (States).**

Lean statement: `D5/S0/Computability/WordRam/Machine.State`

*Formalization.* `D5/S0/Computability/WordRam/Machine.State` (`✓ std3`).

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

A state records a natural program counter, a memory function from naturals to naturals, the unread input tape and the written output tape. The initial memory is zero. Memory addresses are reduced when used.

**Definition 1.4 (Word updates).**

Lean statement: `D5/S0/Computability/WordRam/Machine.setCell`

*Formalization.* `D5/S0/Computability/WordRam/Machine.setCell` (`✓ std3`).

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

For every word length w, memory m, address a and value v, setCell writes v modulo two to the w at address a modulo two to the w and preserves every other memory cell.

**Definition 1.5 (One instruction).**

Lean statement: `D5/S0/Computability/WordRam/Machine.effect`

*Formalization.* `D5/S0/Computability/WordRam/Machine.effect` (`✓ std3`).

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

The instruction effect produces an optional successor state. Produced memory and output values are reduced modulo two to the word length. Subtraction is truncated at zero and division by zero is zero. Halt and a read from an empty tape have no successor.

**Definition 1.6 (Fetch and execute).**

Lean statement: `D5/S0/Computability/WordRam/Machine.step`

*Formalization.* `D5/S0/Computability/WordRam/Machine.step` (`✓ std3`).

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

A step fetches the instruction at the natural program counter and applies its effect. An address beyond the finite program has no successor.

**Definition 1.7 (Exact successful transitions).**

Lean statement: `D5/S0/Computability/WordRam/Machine.run`

*Formalization.* `D5/S0/Computability/WordRam/Machine.run` (`✓ std3`).

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

For any word length w and program p, run(w,p,t,s) is the optional state after t successive transitions starting from s. Zero transitions return s. A failed step yields no result for every positive remaining count.

**Definition 1.8 (The initial state).**

Lean statement: `D5/S0/Computability/WordRam/Machine.initState`

*Formalization.* `D5/S0/Computability/WordRam/Machine.initState` (`✓ std3`).

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

The initial state has program counter zero, zero memory, the supplied input tape and an empty output tape. No length prefix is inserted by this definition.

**Definition 1.9 (Halting and output).**

Lean statement: `D5/S0/Computability/WordRam/Machine.RunsTo`

*Formalization.* `D5/S0/Computability/WordRam/Machine.RunsTo` (`✓ std3`).

*Citation.* Jan Dreier and Claude Fable 5 (2026). *The Word RAM*. URL: <https://github.com/lax-archive/lax-submissions/tree/92ae2d6275d09b856c02d6f851755590fdcb30ed/word-ram>.

*Commentary.*

RunsTo(w,p,x,y,t) means that exactly t successful transitions from the initial state on x reach a state with output tape y whose next step has no successor. The halt instruction has no successful transition and adds no unit to this count.

## References

- Truth anchor: `D5/S0/Computability/WordRam/Machine.Instr`
- Truth anchor: `D5/S0/Computability/WordRam/Machine.Program`
- Truth anchor: `D5/S0/Computability/WordRam/Machine.RunsTo`
- Truth anchor: `D5/S0/Computability/WordRam/Machine.State`
- Truth anchor: `D5/S0/Computability/WordRam/Machine.effect`
- Truth anchor: `D5/S0/Computability/WordRam/Machine.initState`
- Truth anchor: `D5/S0/Computability/WordRam/Machine.run`
- Truth anchor: `D5/S0/Computability/WordRam/Machine.setCell`
- Truth anchor: `D5/S0/Computability/WordRam/Machine.step`
