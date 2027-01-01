# First moves in adversarial communication

## Abstract

Which first moves could give a three-round advantage?

Alice holds x and Bob holds y. Each player can send zero, send one or listen. A sender records its own bit. When both listen, an adversary chooses their received bits independently. CorrectAt means that both output rules recover the same value f(x,y) from their respective event histories on every run. HalfDuplexComputes asks for such a protocol at exactly n rounds. ClassicalComputes asks for a binary protocol tree of depth at most n. The types are unrestricted. An empty output type precludes both kinds of protocol, since the empty history must have an output and a finite tree has a leaf. With an inhabited output type and an empty input product a constant answer works at every budget.

**Theorem 1.1 (A bit selects one of two restrictions).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall f \in X \to \left(Y \to Z\right),\; \forall n \in \mathbb{N},\; \forall r \in X \to \mathit{Bool},\; \forall p \in \mathit{Bool} \to \left(X \to \mathit{Prop}\right),\; \left(\forall x \in X,\; \operatorname{p}\left(\operatorname{r}\left(x\right), x\right)\right) \Rightarrow \left(\left(\forall b \in \mathit{Bool},\; \operatorname{ClassicalComputes}\left(\operatorname{restrict}\left(f, p, b\right), n\right)\right) \Rightarrow \operatorname{ClassicalComputes}\left(f, n + 1\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/FirstActions.classical_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For bit b, restrict(f,p,b) takes a pair consisting of an Alice input x satisfying p(b,x) and any Bob input y to f(x,y). The two sets may overlap. Alice sends r(x) and follows the corresponding tree. Extend each of its Alice queries by a default bit outside that set. The cover condition guarantees that the extension preserves all answers on the selected branch. The root adds one to the common depth bound.

**Theorem 1.2 (Transposing a classical tree).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall f \in X \to \left(Y \to Z\right),\; \forall n \in \mathbb{N},\; \operatorname{ClassicalComputes}\left(f, n\right) \Rightarrow \operatorname{ClassicalComputes}\left(\operatorname{transpose}\left(f\right), n\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/FirstActions.classicalComputes_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transpose exchanges the two arguments. Swap the speakers at every internal node and keep each leaf. Induction on the tree preserves depth and exchanges the two arguments of its evaluation.

**Theorem 1.3 (A local event reveals the chosen action).**

$$\forall a \in \mathit{HalfDuplexAction},\; \forall b \in \mathit{HalfDuplexAction},\; \forall u \in \operatorname{Prod}\left(\mathit{Bool}, \mathit{Bool}\right),\; \operatorname{eventAction}\left(\operatorname{fst}\left(\operatorname{halfDuplexRound}\left(a, b, u\right)\right)\right) = a \land \operatorname{eventAction}\left(\operatorname{snd}\left(\operatorname{halfDuplexRound}\left(a, b, u\right)\right)\right) = b$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/FirstActions.eventAction_round` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The eventAction map reads a sent bit from a sending event and returns listen on either receiving event. Applying it to the two components of one round recovers both chosen actions, even if the adversary supplies the bits.

**Theorem 1.4 (Transposing a correct protocol).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall f \in X \to \left(Y \to Z\right),\; \forall n \in \mathbb{N},\; \forall P \in \operatorname{HalfDuplexProtocol}\left(X, Y, Z\right),\; \operatorname{CorrectAt}\left(P, f, n\right) \Rightarrow \operatorname{CorrectAt}\left(\operatorname{flip}\left(P\right), \operatorname{transpose}\left(f\right), n\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/FirstActions.flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exchange the players and reverse the two components of every adversary choice. Induction on time exchanges the two histories, so each new output rule inherits the other player’s guarantee.

**Theorem 1.5 (Extending a pair of realized histories).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall P \in \operatorname{HalfDuplexProtocol}\left(X, Y, Z\right),\; \forall x \in X,\; \forall y \in Y,\; \forall u \in \mathbb{N} \to \operatorname{Prod}\left(\mathit{Bool}, \mathit{Bool}\right),\; \forall n \in \mathbb{N},\; \forall A \in \operatorname{List}\left(\mathit{HalfDuplexEvent}\right),\; \forall B \in \operatorname{List}\left(\mathit{HalfDuplexEvent}\right),\; \operatorname{run}\left(P, x, y, u, n\right) = \operatorname{pair}\left(A, B\right) \Rightarrow \operatorname{run}\left(P, x, y, u, n + 1\right) = \operatorname{pair}\left(\operatorname{snoc}\left(A, \operatorname{localEvent}\left(\operatorname{aliceAct}\left(P, A, x\right), \operatorname{wire}\left(\operatorname{bobAct}\left(P, B, y\right), \operatorname{fst}\left(\operatorname{u}\left(n\right)\right)\right)\right)\right), \operatorname{snoc}\left(B, \operatorname{localEvent}\left(\operatorname{bobAct}\left(P, B, y\right), \operatorname{wire}\left(\operatorname{aliceAct}\left(P, A, x\right), \operatorname{snd}\left(\operatorname{u}\left(n\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/FirstActions.run_next_views` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write run for the ordered pair of histories, and snoc for appending one event. The action maps aliceAct and bobAct use their own history and input. The wire carries a sent bit, with the specified adversary component as fallback when the other player listens. The localEvent map keeps the sender’s bit and gives the wire value to a listener.

**Theorem 1.6 (Feasibility agrees through two rounds).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall f \in X \to \left(Y \to Z\right),\; \forall n \in \mathbb{N},\; n \le 2 \Rightarrow \left(\operatorname{HalfDuplexComputes}\left(f, n\right) \Leftrightarrow \operatorname{ClassicalComputes}\left(f, n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/FirstActions.feasible_through_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At zero rounds give the leaf the value of Alice’s output on the empty history. At one round the local decisions force an answer computable with one bit. At two rounds, if both players can start by listening, the silence classification gives at most three answers depending on one coordinate. Otherwise one player always starts by sending. Split on that bit and solve each restricted problem in one round. A classical tree in turn admits a simulation with one sender per round.

**Theorem 1.7 (Removing private inputs from output rules).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall f \in X \to \left(Y \to Z\right),\; \forall n \in \mathbb{N},\; \forall P \in \operatorname{HalfDuplexProtocol}\left(X, Y, Z\right),\; \forall A \in X \to \left(\operatorname{List}\left(\mathit{HalfDuplexEvent}\right) \to Z\right),\; \forall B \in Y \to \left(\operatorname{List}\left(\mathit{HalfDuplexEvent}\right) \to Z\right),\; \left(\forall x \in X,\; \forall y \in Y,\; \forall u \in \mathbb{N} \to \operatorname{Prod}\left(\mathit{Bool}, \mathit{Bool}\right),\; \operatorname{A}\left(x, \operatorname{fst}\left(\operatorname{run}\left(P, x, y, u, n\right)\right)\right) = \operatorname{f}\left(x, y\right) \land \operatorname{B}\left(y, \operatorname{snd}\left(\operatorname{run}\left(P, x, y, u, n\right)\right)\right) = \operatorname{f}\left(x, y\right)\right) \Rightarrow \operatorname{HalfDuplexComputes}\left(f, n\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/FirstActions.global_of_local` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose decoders A and B can also read their respective private inputs. For each reachable history choose a compatible input. Splicing two executions at the shared history preserves the other player’s observations and forces agreement of the decoded answers. The chosen input therefore works on every run reaching that history. For unused histories take the original output on the empty history. The action maps are unchanged.

**Theorem 1.8 (A three-round advantage would require every first action on both sides).**

$$\forall X \in \operatorname{Type},\; \forall Y \in \operatorname{Type},\; \forall Z \in \operatorname{Type},\; \forall f \in X \to \left(Y \to Z\right),\; \forall n \in \mathbb{N},\; n \le 3 \Rightarrow \left(\operatorname{ClassicalComputes}\left(f, n\right) \Leftrightarrow \operatorname{ReducedStart}\left(f, n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/HalfDuplex/FirstActions.classical_iff_reduced_start` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

ReducedStart asks for a correct protocol. At n equal to three it additionally requires at least one player to omit some action across all first inputs. Up to two rounds there is no restriction and the previous equivalence applies. At three rounds a simulation with one sender suffices, since two listening inputs would give a silent pair. In reverse, a player who never listens can send the first bit classically. If a bit is missing, a listener facing that player can use the complement of the omitted bit. In a silent round choose the corresponding adversary component to equal that complement. One classical bit and the local inputs then supply compatible first events. Remove the private inputs from the remaining decoders and apply the two-round equivalence on each branch. This condition concerns the existence of a suitable protocol. Other protocols for the same function may use every action.

## References

- Truth anchor: `D5/S0/Computability/HalfDuplex/FirstActions.classicalComputes_flip`
- Truth anchor: `D5/S0/Computability/HalfDuplex/FirstActions.classical_iff_reduced_start`
- Truth anchor: `D5/S0/Computability/HalfDuplex/FirstActions.classical_split`
- Truth anchor: `D5/S0/Computability/HalfDuplex/FirstActions.eventAction_round`
- Truth anchor: `D5/S0/Computability/HalfDuplex/FirstActions.feasible_through_two`
- Truth anchor: `D5/S0/Computability/HalfDuplex/FirstActions.flip`
- Truth anchor: `D5/S0/Computability/HalfDuplex/FirstActions.global_of_local`
- Truth anchor: `D5/S0/Computability/HalfDuplex/FirstActions.run_next_views`
- Dependency: [D5/S0/Computability/HalfDuplex/TwoRounds](TwoRounds.md)
