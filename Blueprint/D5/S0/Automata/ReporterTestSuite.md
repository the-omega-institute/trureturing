# Identifying a periodic reporter with a fixed set of inputs

## Abstract

Silence, repeated suffixes and the least period determine the fewest tests.

A test starts from an unknown history and reads a binary word. Each bit produces one output. After history u and the first j new bits, the output is A(length(u) + j) when the pattern w ends here and blank otherwise. Indices j start at one. Matches may overlap. The empty pattern matches at every step.

Word denotes the finite binary words. Finset(Word) denotes finite sets of these words. Each input in a set S runs on a fresh copy of the same history. TestSuite(w,A,blank,S) means that two histories with identical output lists for every input in S have identical output lists for all finite continuations. The cost card(S) counts inputs.

Write tail(w) for w without its first bit, or the empty word if w is empty. L(t) is the greatest length of a nonempty suffix of t that also starts earlier in t, with zero as the default. Occurrences may overlap. The function ite takes a condition and returns its second argument if the condition holds and its third otherwise. Subtraction of natural numbers stops at zero.

Suffix(y,t) means that t ends with y. Nonempty(y) excludes the empty word. Forces(w,A,blank,y) means there exist histories u and v such that for every input x their complete output lists differ exactly when x starts with y.

**Theorem 1.1 (When a suffix forces a test prefix).**

$$\forall Y \in \operatorname{Type},\; \forall w \in Word,\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; \forall y \in Word,\; Suffix\left(y, tail\left(w\right)\right) \Rightarrow \left(Nonempty\left(y\right) \Rightarrow (Forces\left(w, A, blank, y\right) \Leftrightarrow (\exists n \in \mathbb{N},\; (length\left(w\right) \le n \land A\left(n\right) \ne blank)))\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ReporterTestSuite.forced_iff_active` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The schedule need not be periodic. If every label from time length(w) onward is blank, no match can give a nonblank output. Even the input y cannot distinguish any histories in that case. Otherwise write the pattern as its first bit, an intervening word and y. Choose the padding length so that completing y gives an active output. Pad with copies of the bit opposite the first bit of the pattern, then append the part of the pattern before y. Flip the first bit of that part in the second history. No match can begin inside the padding. A later start behaves identically in both runs. A match starting at the flipped bit occurs only in the first run, just when y ends.

**Theorem 1.2 (The least number of tests and a suite attaining it).**

$$\forall Y \in \operatorname{Type},\; \forall q \in \mathbb{N},\; 0 < q \Rightarrow \left(\forall w \in Word,\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; (\forall t \in \mathbb{N},\; A\left(t + q\right) = A\left(t\right)) \Rightarrow \left((\forall k \in \mathbb{N},\; 0 < k \Rightarrow \left((\forall t \in \mathbb{N},\; A\left(t + k\right) = A\left(t\right)) \Rightarrow q \le k\right)) \Rightarrow ((\exists S \in Finset\left(Word\right),\; (TestSuite\left(w, A, blank, S\right) \land card\left(S\right) = ite\left((\forall t \in \mathbb{N},\; A\left(t\right) = blank), 0, max\left(ite\left(1 < q, 1, 0\right), length\left(tail\left(w\right)\right) - L\left(tail\left(w\right)\right)\right)\right))) \land (\forall n \in \mathbb{N},\; (\exists S \in Finset\left(Word\right),\; (TestSuite\left(w, A, blank, S\right) \land card\left(S\right) = n)) \Rightarrow ite\left((\forall t \in \mathbb{N},\; A\left(t\right) = blank), 0, max\left(ite\left(1 < q, 1, 0\right), length\left(tail\left(w\right)\right) - L\left(tail\left(w\right)\right)\right)\right) \le n))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ReporterTestSuite.minimum_tests` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When all labels are blank, every history has the same behavior. Otherwise periodicity gives a nonblank label at some time at least length(w). Every nonempty suffix of the tail must begin some test. Suffixes maximal under the prefix order need different tests. A suffix extends to a longer suffix as a prefix exactly when it occurs earlier. Every shorter suffix of a repeated suffix repeats too. Thus the maximal lengths run from L plus one through the tail length. These tests see every possible match involving an earlier bit. For a constant clock, this family suffices even when it is empty. For a nonconstant clock, histories in different phases require at least one test. To separate all such phases, extend the tests by q blocks ending in w, each of length q times length(w) plus one. If the clock is nonconstant and there are no forced prefixes, use the concatenated blocks as one test. Block ends visit every residue, revealing the entire table rotation. This suite therefore attains the lower bound.

## References

- Truth anchor: `D5/S0/Automata/ReporterTestSuite.forced_iff_active`
- Truth anchor: `D5/S0/Automata/ReporterTestSuite.minimum_tests`
- Dependency: [D5/S0/Automata/PeriodicReport](PeriodicReport.md)
