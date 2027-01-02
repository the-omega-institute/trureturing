# Two different answers force a reply

## Abstract

What can a sender learn in the last round?

Fix two rounds of a half-duplex protocol. A row is an Alice view and a column is a Bob view. The relation R specifies which pairs can occur together. The value of f labels each related pair. Suppose Alice sends bit t on row x and two columns on that row have different labels. She must distinguish them by the end of the last round. How much does this tell us about Bob?

A plan specifies an action, a last action given the first incoming bit, and an answer given both incoming bits. The wire carries a sent bit and otherwise supplies the indicated noise bit. Edge requires both answers to equal the label for all four noise bits. V records the send and the variation on the row. Matches permits a row to send t or to listen.

**Theorem 1.1 (One observation at a shared column suffices).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall R \in X \to \left(Y \to \mathit{Prop}\right),\; \forall f \in X \to \left(Y \to Z\right),\; \forall A \in X \to \operatorname{Plan}\left(Z\right),\; \forall B \in Y \to \operatorname{Plan}\left(Z\right),\; \forall x \in X,\; \forall t \in \mathit{Bool},\; \left(\forall y \in Y,\; \operatorname{R}\left(x, y\right) \Rightarrow \operatorname{Edge}\left(\operatorname{A}\left(x\right), \operatorname{B}\left(y\right), \operatorname{f}\left(x, y\right)\right)\right) \Rightarrow \left(\left(\forall u \in X,\; \forall y \in Y,\; \operatorname{Matches}\left(\operatorname{action}\left(\operatorname{A}\left(u\right)\right), t\right) \Rightarrow \left(\operatorname{R}\left(x, y\right) \Rightarrow \left(\operatorname{R}\left(u, y\right) \Rightarrow \operatorname{answer}\left(\operatorname{B}\left(y\right), \operatorname{wire}\left(\operatorname{action}\left(\operatorname{A}\left(u\right)\right), t\right), \operatorname{wire}\left(\operatorname{last}\left(\operatorname{A}\left(u\right), \operatorname{wire}\left(\operatorname{action}\left(\operatorname{B}\left(y\right)\right), \mathit{false}\right)\right), \mathit{false}\right)\right) = \operatorname{f}\left(u, y\right)\right)\right)\right) \Rightarrow \left(\left(\forall i \in \mathit{Bool},\; \operatorname{last}\left(\operatorname{A}\left(x\right), i\right) = \operatorname{last}\left(\operatorname{A}\left(x\right), \mathit{false}\right)\right) \Rightarrow \left(\left(\forall y \in Y,\; \operatorname{R}\left(x, y\right) \Rightarrow \operatorname{answer}\left(\operatorname{A}\left(x\right), \operatorname{wire}\left(\operatorname{action}\left(\operatorname{B}\left(y\right)\right), \mathit{false}\right)\right) = \operatorname{answer}\left(\operatorname{A}\left(x\right), \mathit{false}\right)\right) \Rightarrow \left(\left(\forall b \in \mathit{Bool},\; \operatorname{last}\left(\operatorname{A}\left(x\right), \mathit{false}\right) = \operatorname{send}\left(b\right) \Rightarrow \left(\forall d \in \mathit{Bool},\; \operatorname{answer}\left(\operatorname{A}\left(x\right), \mathit{false}, d\right) = \operatorname{answer}\left(\operatorname{A}\left(x\right), \mathit{false}, \mathit{false}\right)\right)\right) \Rightarrow \left(\operatorname{V}\left(R, f, A, x, t\right) \Rightarrow \operatorname{SenderRigidity}\left(R, f, A, B, x, t\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/SenderRigidity.sender_rigidity_exact_of_local_conditions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Require Edge on the chosen row. Alice's last action is constant there. For the first incoming bits sampled with false noise, her answer function agrees with its value at false. If her last action at false sends, her answer at false ignores the final bit. Sending again would then make all labels equal. She must listen. Her two answers at first bit false therefore give the entire row range, and variation makes both distinct and attained. Each neighbor must send the unique bit selecting its label. Listening would let noise select either answer. Bob's own answer after t is the row label for both final noise values. At a matching row sharing that column, the second premise checks only Bob's answer at one noise tuple. He sees t there too, so the labels agree. SenderRigidity collects these conclusions.

## References

- Truth anchor: `D5/S0/Computability/HalfDuplex/SenderRigidity.sender_rigidity_exact_of_local_conditions`
- Dependency: [D5/S0/Computability/HalfDuplex/Compatibility](Compatibility.md)
