# Exact state cost of periodic occurrence reporting

## Abstract

The least output period and active residues determine the reporter size.

How much memory does a machine need to announce a binary pattern as it reads? A hit at position t carries the label A(t). A miss gives the blank label. Even a hit can be silent when its label is blank. The machine receives one bit per step and has no external clock.

Word denotes a finite list of bits. Machine(S,Y) has a fixed initial state in S and two total functions on a state and a bit. They return the next state and the current output in Y. Reachable(M) consists of the states reached by finite words, including the initial state. The anonymous bracket in each existence claim requires a finite enumeration of S. The output type Y may be arbitrary.

TraceCorrectNat requires the complete list of outputs on every input. A hit means that w is a suffix of the bits read so far. The first bit has position one. Overlaps count. The empty word matches after every bit, and the machine emits nothing on empty input.

The table starts at index zero. Write ZMod(q) for residues modulo q, and val for the least nonnegative representative. The set in the bound contains the residues a for which A(val(a)) differs from blank. Each such residue counts once even if labels repeat. Subtraction on natural numbers stops at zero.

**Theorem 1.1 (The exact minimum for a least-period output table).**

$$\forall Y \in \operatorname{Type},\; \forall q \in \mathbb{N},\; 0 < q \Rightarrow \left(\forall w \in Word,\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; (\forall t \in \mathbb{N},\; A\left(t + q\right) = A\left(t\right)) \Rightarrow \left((\forall k \in \mathbb{N},\; 0 < k \Rightarrow \left((\forall t \in \mathbb{N},\; A\left(t + k\right) = A\left(t\right)) \Rightarrow q \le k\right)) \Rightarrow ((\exists S \in \operatorname{Type},\; \exists [Fintype\left(S\right)], \exists M \in Machine\left(S, Y\right),\; (TraceCorrectNat\left(w, A, blank, M\right) \land card\left(Reachable\left(M\right)\right) = q + (\lvert w\rvert - 1) \cdot card\left(\left\{A\left(val\left(a\right)\right) \ne blank \mid a \in ZMod\left(q\right)\right\}\right))) \land (\forall n \in \mathbb{N},\; (\exists S \in \operatorname{Type},\; \exists [Fintype\left(S\right)], \exists M \in Machine\left(S, Y\right),\; (TraceCorrectNat\left(w, A, blank, M\right) \land card\left(Reachable\left(M\right)\right) = n)) \Rightarrow q + (\lvert w\rvert - 1) \cdot card\left(\left\{A\left(val\left(a\right)\right) \ne blank \mid a \in ZMod\left(q\right)\right\}\right) \le n))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PeriodicReport.exact_minimum_nat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A prefix is useful if it ends the current history and completing it would produce a nonblank label. Store the phase and the longest useful proper prefix. Every shorter candidate is a suffix of this one. Reading a bit preserves the scheduled finishing phase of each candidate it extends. This gives one state per phase with no positive prefix and one per positive proper prefix length and active finishing residue. To realize a chosen prefix, pad it on the left with copies of the bit opposite the first bit of the pattern. Completing the longer prefix distinguishes different lengths. The least period separates phases by a continuation ending in the pattern. An extra whole period of padding ensures that this continuation emits an output even when the pattern is empty. Thus every correct machine reaches at least the displayed number of states, and the construction attains it.

For a table on residues, Correct requires the prescribed output after every history and next bit, with the new length taken modulo q. This is equivalent to full trace equality for the periodic extension. Active(A,blank) consists of the residues where A differs from blank. For a member e of this set, val(e) denotes its underlying residue.

**Theorem 1.2 (The exact minimum for distinct active labels).**

$$\forall Y \in \operatorname{Type},\; \forall q \in \mathbb{N},\; 0 < q \Rightarrow \left(\forall w \in Word,\; \forall A \in (ZMod\left(q\right) \to Y),\; \forall blank \in Y,\; (0 < card\left(Active\left(A, blank\right)\right)) \Rightarrow \left((\forall e \in Active\left(A, blank\right),\; \forall f \in Active\left(A, blank\right),\; A\left(val\left(e\right)\right) = A\left(val\left(f\right)\right) \Rightarrow e = f) \Rightarrow ((\exists S \in \operatorname{Type},\; \exists [Fintype\left(S\right)], \exists M \in Machine\left(S, Y\right),\; (Correct\left(w, A, blank, M\right) \land card\left(Reachable\left(M\right)\right) = q + (\lvert w\rvert - 1) \cdot card\left(Active\left(A, blank\right)\right))) \land (\forall n \in \mathbb{N},\; (\exists S \in \operatorname{Type},\; \exists [Fintype\left(S\right)], \exists M \in Machine\left(S, Y\right),\; (Correct\left(w, A, blank, M\right) \land card\left(Reachable\left(M\right)\right) = n)) \Rightarrow q + (\lvert w\rvert - 1) \cdot card\left(Active\left(A, blank\right)\right) \le n))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/PeriodicReport.distinct_phase_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose an active residue. A shift preserving the table must send this residue to another active residue with the same label. Injectivity on active residues forces the residue to remain fixed, so the shift is zero. The cyclic minimum theorem now gives attainment and the matching reachable-state lower bound.

## References

- Truth anchor: `D5/S0/Automata/PeriodicReport.distinct_phase_minimum`
- Truth anchor: `D5/S0/Automata/PeriodicReport.exact_minimum_nat`
