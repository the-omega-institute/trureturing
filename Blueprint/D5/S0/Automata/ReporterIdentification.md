# When can a single run identify the initial state?

## Abstract

For nonsilent periodic tables either single-run test works iff the tail is unary.

A binary pattern w is observed against a periodic table A with values in the output type Y. Reading a bit at total length t emits A(t) if the word so far ends in w, and blank otherwise. The empty pattern always matches. There is no observation before the run.

Two initial histories are equivalent when they have the same list of outputs on every continuation. Preset asks for one word, possibly empty, whose observations identify the initial equivalence class. Adaptive allows a tree that chooses each bit from previous outputs and stops within a uniform finite bound. Both use one copy without resets. Write tail(w) for the word after removing its first bit, with the empty word unchanged. A unary tail contains at most one of the two bits true and false. This includes an empty tail.

**Theorem 1.1 (Feedback preserves feasibility for nonsilent periodic tables).**

$$\forall Y \in \operatorname{Type},\; \forall q \in \mathbb{N},\; 0 < q \Rightarrow \left(\forall w \in Word,\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; (\forall t \in \mathbb{N},\; A\left(t + q\right) = A\left(t\right)) \Rightarrow \left((\exists t \in \mathbb{N},\; A\left(t\right) \ne blank) \Rightarrow ((Adaptive\left(w, A, blank\right) \Leftrightarrow Preset\left(w, A, blank\right)) \land (Preset\left(w, A, blank\right) \Leftrightarrow \neg (true \in tail\left(w\right) \land false \in tail\left(w\right))))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ReporterIdentification.adaptive_iff_preset_and_unary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fixed word gives a tree that ignores feedback. If the tail contains both bits, either choice of the first bit loses a distinction. Indeed, choose a suffix of the tail starting with the opposite bit. Periodicity gives arbitrarily late active outputs, so the forced prefix theorem supplies two different histories that agree on every continuation beginning with the chosen bit. They follow the same branch at every subsequent step. A tree stopping at the root also fails. Conversely, when the tail is unary, every nonempty proper suffix occurs earlier in that tail. At the least positive period the minimum suite theorem therefore gives at most one test. Use the empty word when that suite is empty.

## References

- Truth anchor: `D5/S0/Automata/ReporterIdentification.adaptive_iff_preset_and_unary`
- Dependency: [D5/S0/Automata/ReporterTestSuite](ReporterTestSuite.md)
