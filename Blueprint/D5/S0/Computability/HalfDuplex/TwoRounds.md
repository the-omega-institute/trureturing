# The cost of initial silence

## Abstract

Which functions allow both players to listen in the first of two rounds?

Alice has x and Bob has y. Both must output f(x,y) from their own events after exactly two rounds. A sender records its own bit, including on collision. Two listeners receive arbitrary, independently chosen bits. SilentRuns requires one protocol that is correct for every input and adversary and has some input pair on which both players listen first.

Rows means each row is constant. Rows applied to the transpose says each column is constant. SmallRange requires one attained output and two further values, possibly repeated, that together cover all outputs. The attained value rules out empty input products, which supply no witness for silence.

The operational definitions are those of Lean4Human 9F5D. The local event notation adapts TwoRoundViews by chronoai-shining. The classification extends the two-round analysis used for Kuptsov’s depth-three question.

**Theorem 1.1 (Silence permits three values of one coordinate).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall f \in X \to \left(Y \to Z\right),\; \operatorname{SilentRuns}\left(f\right) \Leftrightarrow \left(\left(\operatorname{Rows}\left(f\right) \lor \operatorname{Rows}\left(\operatorname{transpose}\left(f\right)\right)\right) \land \operatorname{SmallRange}\left(f\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/TwoRounds.silent_runs_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose an initial listener on Bob’s side can listen again. On an initially listening row, the adversary can reproduce both of Alice’s observations against that column. Hence every such row is constant. In a row starting with a send, a second send or a constant decoder also fixes the output. Otherwise Bob must send second. His first view can be reproduced against an initially listening row, forcing equality with that row. If Bob always sends after either first received bit, replay against a listening Alice input makes each initially listening column constant. The extension argument with roles exchanged covers all columns.

Transpose if needed so rows are constant. Fix a listening Bob input and tabulate his decoder by two bits. When Bob sends in round two he ignores the second bit. Fix Alice’s initially listening input and her first received bit. Both choices of Bob’s first bit then allow the same second parameter and give the same output. Two entries coincide, leaving at most three values. Row constancy extends this bound to the whole input product.

Conversely, for the attained default value Alice listens and then sends zero. For the two other values she sends their distinguishing bit and then one. Test the default first to allow repeated values. Bob always listens. The last bit tells him when to ignore his first bit. Alice’s own history identifies the answer. Transposition covers the other orientation.

## References

- Truth anchor: `D5/S0/Computability/HalfDuplex/TwoRounds.silent_runs_iff`
- Dependency: [D5/S0/Computability/HalfDuplex/Protocol](Protocol.md)
