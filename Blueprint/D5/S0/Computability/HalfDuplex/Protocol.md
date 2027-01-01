# One sender per round

## Abstract

Can private histories determine who speaks next without an agreed schedule?

Alice knows x and Bob knows y. They must both report f(x,y). A classical protocol is a binary tree. Each internal node names a speaker who sends one bit determined by that speaker’s input. ClassicalComputes(f,h) requires worst-case depth at most h.

In HalfDuplexComputes(f,h) the parties act simultaneously for exactly h rounds. A sender records the bit sent. A listener records the other party’s bit, or an arbitrary bit when both listen. The two arbitrary bits can differ. Actions use the private input and local history, while the final outputs use local histories alone. Correctness is required for every adversary.

WithOneSender(f,h) additionally requires exactly one sender at every reachable round. The condition concerns actual pairs of histories. It imposes no constraints on pairs that cannot arise.

The operational definitions follow Lean4Human 9F5D. The simulation adapts ProtocolSimulation by chronoai-shining. The rectangle construction here proves the reverse implication for one sender. Kuptsov’s Problem 2 concerns unrestricted protocols through three rounds.

**Theorem 1.1 (A private choice of speaker still gives a classical tree).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall f \in X \to \left(Y \to Z\right),\; \forall h \in \mathbb{N},\; \operatorname{ClassicalComputes}\left(f, h\right) \Leftrightarrow \operatorname{WithOneSender}\left(f, h\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/Protocol.classical_iff_one_sender` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The simulation keeps the same classical node in both histories. After reaching a leaf, Alice sends a dummy bit and Bob listens. Conversely, fix the two histories on a rectangle of inputs. On a nonempty rectangle, fix one of Bob’s inputs. The requirement of exactly one sender fixes Alice’s role across the entire row set. Fixing any one row then fixes Bob’s role on every column. The transmitted bit splits only the speaker’s set, producing two rectangles for the recursive construction. Empty branches can use an output supplied by the protocol. At zero remaining rounds the local output gives the correct leaf.

**Theorem 1.2 (Classical simulation preserves the budget).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall f \in X \to \left(Y \to Z\right),\; \forall h \in \mathbb{N},\; \operatorname{ClassicalComputes}\left(f, h\right) \Rightarrow \operatorname{HalfDuplexComputes}\left(f, h\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/Protocol.classical_translates_halfDuplex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep the same protocol and its two correct outputs. Removing the constraint on the number of senders leaves a legal adversarial protocol for the same h rounds. This implication applies at arbitrary depth. The converse with silence and simultaneous sending needs a separate argument.

## References

- Truth anchor: `D5/S0/Computability/HalfDuplex/Protocol.classical_iff_one_sender`
- Truth anchor: `D5/S0/Computability/HalfDuplex/Protocol.classical_translates_halfDuplex`
