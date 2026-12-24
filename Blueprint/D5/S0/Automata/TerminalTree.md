# Terminal blocks and comparison of two branch lengths

## Abstract

Two exhaustive components compare branch lengths beyond finite tree recognition.

**Definition 1.1 (Configurations).**

Lean statement: `D5/S0/Automata/TerminalTree.Tree`

*Formalization.* `D5/S0/Automata/TerminalTree.Tree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The alphabet has a leaf a, a unary letter u and a binary letter g. Partial evaluations may also have states at leaves.

**Definition 1.2 (Ground trees).**

Lean statement: `D5/S0/Automata/TerminalTree.Input`

*Formalization.* `D5/S0/Automata/TerminalTree.Input` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Taking the state type to be empty leaves only input symbols.

**Definition 1.3 (Initial configuration).**

Lean statement: `D5/S0/Automata/TerminalTree.start`

*Formalization.* `D5/S0/Automata/TerminalTree.start` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The initial tree contains exactly the input symbols in their original positions.

**Definition 1.4 (Transition sets).**

Lean statement: `D5/S0/Automata/TerminalTree.Rules`

*Formalization.* `D5/S0/Automata/TerminalTree.Rules` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A set of rules gives the possible state outputs for each symbol and each tuple of child states.

**Definition 1.5 (One bottom-up step).**

Lean statement: `D5/S0/Automata/TerminalTree.Step`

*Formalization.* `D5/S0/Automata/TerminalTree.Step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A rule can replace a node whose children have become states. Steps in a proper subtree leave the surrounding context intact.

**Definition 1.6 (Exhaustion).**

Lean statement: `D5/S0/Automata/TerminalTree.Stuck`

*Formalization.* `D5/S0/Automata/TerminalTree.Stuck` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A component is stuck when it cannot take a step anywhere. Even a rule producing a rejecting state prevents a switch.

**Definition 1.7 (Terminal blocks).**

Lean statement: `D5/S0/Automata/TerminalTree.Block`

*Formalization.* `D5/S0/Automata/TerminalTree.Block` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A block takes one or more steps in a single component and ends when that component is stuck.

**Definition 1.8 (Terminal acceptance).**

Lean statement: `D5/S0/Automata/TerminalTree.Terminal`

*Formalization.* `D5/S0/Automata/TerminalTree.Terminal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The initial tree must reach a single final state through a sequence of blocks. A final state already admits no step.

**Definition 1.9 (Ordinary runs).**

Lean statement: `D5/S0/Automata/TerminalTree.Eval`

*Formalization.* `D5/S0/Automata/TerminalTree.Eval` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each internal node there must be states attainable on its children that allow the proposed parent state.

**Definition 1.10 (Recognizable languages).**

Lean statement: `D5/S0/Automata/TerminalTree.Recognizable`

*Formalization.* `D5/S0/Automata/TerminalTree.Recognizable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite nondeterministic bottom-up automaton must agree with membership on every ground tree.

**Definition 1.11 (Languages for a component set).**

Lean statement: `D5/S0/Automata/TerminalTree.WithComponents`

*Formalization.* `D5/S0/Automata/TerminalTree.WithComponents` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite state space and final set are shared by all components. Each component supplies its own rules.

**Theorem 1.12 (One component gives ordinary recognition).**

Lean statement: `D5/S0/Automata/TerminalTree.one_iff_recognizable`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/TerminalTree.one_iff_recognizable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each step preserves the possibility of any evaluation that survives it. Conversely the reductions for the child evaluations can be concatenated inside the parent context before the last transition. A full reduction to a final state can therefore form a single terminal block.

**Definition 1.13 (A two-state comparison).**

Lean statement: `D5/S0/Automata/TerminalTree.compareRules`

*Formalization.* `D5/S0/Automata/TerminalTree.compareRules` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Component A sends the leaf to false and a unary node over true to false. Component B sends a unary node over false to true. At the binary node with children false and true, A accepts and B rejects.

**Definition 1.14 (Unary branch).**

Lean statement: `D5/S0/Automata/TerminalTree.tower`

*Formalization.* `D5/S0/Automata/TerminalTree.tower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A branch is formed by adding a specified number of unary nodes above a given tree.

**Definition 1.15 (Opposite parities).**

Lean statement: `D5/S0/Automata/TerminalTree.sample`

*Formalization.* `D5/S0/Automata/TerminalTree.sample` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two branches of the sample have 2r and 2s plus one unary nodes respectively.

**Definition 1.16 (The comparison language).**

Lean statement: `D5/S0/Automata/TerminalTree.language`

*Formalization.* `D5/S0/Automata/TerminalTree.language` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The final set of the two-component machine consists of true alone.

**Theorem 1.17 (The left branch must finish last).**

Lean statement: `D5/S0/Automata/TerminalTree.accepts_comparison`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/TerminalTree.accepts_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tree indexed by r and s is accepted exactly when s is less than r. The first block takes both leaves. A sweep in one component is invariant under each individual step of that component and ends stuck. Each remaining branch advances by one unary node per turn. The last branch to finish determines which component consumes the root. With zero and one unary nodes B finishes last and rejects. With two and one A finishes last and accepts.

**Theorem 1.18 (Infinitely many distinct sets of possible states).**

Lean statement: `D5/S0/Automata/TerminalTree.not_recognizable_of_comparison`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/TerminalTree.not_recognizable_of_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two left branches indexed by i and j give identical sets of possible states, substituting either in the same binary context must give the same decision. The right branches indexed by i and j force both inequalities between the indices. This would inject the natural numbers into the powerset of a finite state set.

**Theorem 1.19 (Strict increase from one component to two).**

Lean statement: `D5/S0/Automata/TerminalTree.result`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/TerminalTree.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Ramanujan asks in Problem 6.1 of Blackboards on Trees whether terminal mode exceeds recognizable tree languages. On this three-symbol alphabet, duplicating a component preserves its language. The comparison language belongs to the two-component class and the context argument excludes every one-component automaton.

## References

- Truth anchor: `D5/S0/Automata/TerminalTree.Block`
- Truth anchor: `D5/S0/Automata/TerminalTree.Eval`
- Truth anchor: `D5/S0/Automata/TerminalTree.Input`
- Truth anchor: `D5/S0/Automata/TerminalTree.Recognizable`
- Truth anchor: `D5/S0/Automata/TerminalTree.Rules`
- Truth anchor: `D5/S0/Automata/TerminalTree.Step`
- Truth anchor: `D5/S0/Automata/TerminalTree.Stuck`
- Truth anchor: `D5/S0/Automata/TerminalTree.Terminal`
- Truth anchor: `D5/S0/Automata/TerminalTree.Tree`
- Truth anchor: `D5/S0/Automata/TerminalTree.WithComponents`
- Truth anchor: `D5/S0/Automata/TerminalTree.accepts_comparison`
- Truth anchor: `D5/S0/Automata/TerminalTree.compareRules`
- Truth anchor: `D5/S0/Automata/TerminalTree.language`
- Truth anchor: `D5/S0/Automata/TerminalTree.not_recognizable_of_comparison`
- Truth anchor: `D5/S0/Automata/TerminalTree.one_iff_recognizable`
- Truth anchor: `D5/S0/Automata/TerminalTree.result`
- Truth anchor: `D5/S0/Automata/TerminalTree.sample`
- Truth anchor: `D5/S0/Automata/TerminalTree.start`
- Truth anchor: `D5/S0/Automata/TerminalTree.tower`
