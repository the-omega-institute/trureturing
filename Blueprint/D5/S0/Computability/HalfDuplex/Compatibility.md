# Testing the last two rounds on reachable pairs

## Abstract

Which first views must agree in a three-round protocol?

A first view consists of one private input and the corresponding first event. Alice sends her input bit and Bob listens. Alice can record sending one. Bob can record receiving zero. Both records occur, yet they cannot occur together in this protocol. Testing every pair of individual records would therefore impose an extra condition on the answers. The relation ReachableEdge pairs two views when one first round produces both events. The label of the edge is the value of the target function on the two original inputs.

**Theorem 1.1 (When can one plan be realized?).**

$$\forall Z \in \operatorname{Type},\; \forall a \in \operatorname{Plan}\left(Z\right),\; \forall e \in \mathit{HalfDuplexEvent},\; \operatorname{Valid}\left(a\right) \Leftrightarrow \left(\exists act \in \operatorname{List}\left(\mathit{HalfDuplexEvent}\right) \to \mathit{HalfDuplexAction},\; \exists out \in \operatorname{List}\left(\mathit{HalfDuplexEvent}\right) \to Z,\; \operatorname{actualLocalPlan}\left(\mathit{act}, \mathit{out}, e\right) = a\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/Compatibility.valid_iff_realizable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A plan records an action, a last action depending on one bit, and an answer depending on two bits. Validity requires that sending hides the incoming bit from every later decision. For a fixed first event, read each later bit from its recorded event. A receiver recovers the incoming bit. A sender recovers the bit sent, and validity makes that substitution harmless. This realizes even the answers off the reachable runs of a particular partner. A common decoder across several plans can require extra agreement.

**Theorem 1.2 (Every reachable edge has the right answers).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall P \in \operatorname{HalfDuplexProtocol}\left(X, Y, Z\right),\; \forall f \in X \to \left(Y \to Z\right),\; \operatorname{CorrectAt}\left(P, f, 3\right) \Rightarrow \left(\operatorname{Sound}\left(\operatorname{ReachableEdge}\left(P\right), \operatorname{label}\left(f\right), \operatorname{planA}\left(P\right), \operatorname{planB}\left(P\right)\right) \land \left(\left(\forall x \in \operatorname{FirstView}\left(X\right),\; \operatorname{Valid}\left(\operatorname{planA}\left(P, x\right)\right)\right) \land \left(\forall y \in \operatorname{FirstView}\left(Y\right),\; \operatorname{Valid}\left(\operatorname{planB}\left(P, y\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/Compatibility.sound_actual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sound means that on every related pair, for all four remaining adversarial bits, both continuations return the edge label. Choose a first-round witness for the given edge and append the two adversarial bit pairs. Unfolding the three events gives precisely the answers of the extracted plans. Each plan also satisfies validity, even at a view with no incident edge.

**Theorem 1.3 (Exchange the two players).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall R \in X \to \left(Y \to \mathit{Prop}\right),\; \forall f \in X \to \left(Y \to Z\right),\; \forall A \in X \to \operatorname{Plan}\left(Z\right),\; \forall B \in Y \to \operatorname{Plan}\left(Z\right),\; \operatorname{Sound}\left(R, f, A, B\right) \Rightarrow \operatorname{Sound}\left(\operatorname{flip}\left(R\right), \operatorname{flip}\left(f\right), B, A\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/Compatibility.sound_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reverse the arguments of the relation and the target function, and exchange the two plan families. Swapping the two adversarial bits in each remaining round exchanges the two answer equations. This permits the same local reasoning on columns as on rows.

**Theorem 1.4 (The edge test is sufficient).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall P \in \operatorname{HalfDuplexProtocol}\left(X, Y, Z\right),\; \forall f \in X \to \left(Y \to Z\right),\; \operatorname{CorrectAt}\left(P, f, 3\right) \Leftrightarrow \operatorname{Sound}\left(\operatorname{ReachableEdge}\left(P\right), \operatorname{label}\left(f\right), \operatorname{planA}\left(P\right), \operatorname{planB}\left(P\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/Compatibility.correctAt_iff_sound_actual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a run of the fixed protocol, its first bit pair witnesses an edge. Apply agreement there to the actual next two bit pairs. The extracted plans use the original history decoders, so their outputs are exactly those of the run. The argument allows both players to send or both to listen. It uses no assumptions about the size of the input or output types.

## References

- Truth anchor: `D5/S0/Computability/HalfDuplex/Compatibility.correctAt_iff_sound_actual`
- Truth anchor: `D5/S0/Computability/HalfDuplex/Compatibility.sound_actual`
- Truth anchor: `D5/S0/Computability/HalfDuplex/Compatibility.sound_flip`
- Truth anchor: `D5/S0/Computability/HalfDuplex/Compatibility.valid_iff_realizable`
- Dependency: [D5/S0/Computability/HalfDuplex/FirstActions](FirstActions.md)
