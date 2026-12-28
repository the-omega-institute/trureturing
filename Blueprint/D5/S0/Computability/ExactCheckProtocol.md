# Half-duplex blocks with exact receipt checks

## Abstract

Compatibility characterizes valid fixed-action half-duplex blocks of any length.

Each player chooses a schedule of d actions from the player's own label. Sending a bit imposes no check. Listening requires a specified bit. Two simultaneous sends are lost. A single listener hears the sent bit. When both players listen, an adversary supplies their two bits independently. Even after a failed check, the schedules stay fixed.

Each player takes the conjunction of all local checks. Two additional directed rounds exchange these pass bits. Both players output their conjunction. Write I for the label type, p for the two schedules and Noise for the sequences of adversarial bit pairs.

**Definition 1.1 (An adversary-independent fooling family).**

$$\forall I \in \operatorname{Type},\; \forall d \in \mathbb{N},\; \forall p \in Protocol\left(I, d\right),\; Valid\left(p\right) \Leftrightarrow ((\forall i \in I,\; \forall j \in I,\; \forall z \in Noise\left(d\right),\; \forall y \in Noise\left(d\right),\; outputs\left(p, i, j, z\right) = outputs\left(p, i, j, y\right)) \land \left((\forall i \in I,\; \forall z \in Noise\left(d\right),\; outputs\left(p, i, i, z\right) = (true, true)) \land (\forall i \in I,\; \forall j \in I,\; i \neq j \Rightarrow ((\forall z \in Noise\left(d\right),\; outputs\left(p, i, j, z\right) = (false, false)) \lor (\forall z \in Noise\left(d\right),\; outputs\left(p, j, i, z\right) = (false, false))))\right))$$

*Formalization.* `D5/S0/Computability/ExactCheckProtocol.Valid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every ordered pair of labels must give the same outputs under all noise. Equal labels must give two positive answers. For distinct labels at least one order must give two negative answers under all noise.

On a diagonal input the players can both send, or one sends and the other expects exactly that bit. Number the four send pairs 00, 01, 10, 11 from zero through three. Letters four and five describe Alice sending zero or one to Bob, and six and seven describe Bob sending zero or one to Alice. A row is a word of length d in these eight letters.

**Definition 1.2 (Tests in both directions).**

$$\forall d \in \mathbb{N},\; \forall u \in Row\left(d\right),\; \forall v \in Row\left(d\right),\; Compatible\left(u, v\right) \Leftrightarrow ((Silent\left(u, v\right) \Rightarrow Mismatch\left(u, v\right)) \land \left((Silent\left(v, u\right) \Rightarrow Mismatch\left(v, u\right)) \land (Mismatch\left(u, v\right) \lor Mismatch\left(v, u\right))\right))$$

*Formalization.* `D5/S0/Computability/ExactCheckProtocol.Compatible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use Alice's actions from the first row and Bob's from the second. Silent means that both listen in some round. Mismatch means that a lone listener receives the wrong bit in some round. The first two implications enforce determinism in each direction. The last clause separates the labels.

**Definition 1.3 (Pairwise compatibility).**

$$\forall I \in \operatorname{Type},\; \forall d \in \mathbb{N},\; \forall w \in (I \to Row\left(d\right)),\; Family\left(w\right) \Leftrightarrow (\forall i \in I,\; \forall j \in I,\; i \neq j \Rightarrow Compatible\left(w\left(i\right), w\left(j\right)\right))$$

*Formalization.* `D5/S0/Computability/ExactCheckProtocol.Family` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Test all distinct labels. A row has no mismatch with itself, so compatible rows at distinct labels must also be distinct words.

**Theorem 1.4 (Reconstructing the schedules from rows).**

$$\forall I \in \operatorname{Type},\; \forall d \in \mathbb{N},\; \forall p \in Protocol\left(I, d\right),\; Valid\left(p\right) \Leftrightarrow \left(\exists w \in (I \to Row\left(d\right)),\; (decoded\left(w\right) = p \land \left(Injective\left(w\right) \land Family\left(w\right)\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/ExactCheckProtocol.valid_iff_compatible_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A mismatch forces rejection. In its absence, the adversary can choose all expected bits and force acceptance. If both players ever listen, one wrong noise bit can then force rejection instead. Applied on the diagonal this leaves exactly the eight letters. Reading their two components recovers both schedules, even at off-diagonal inputs. Conversely the two directional tests make the decoded output independent of the adversary, and separation supplies a rejecting order for every unequal pair.

**Lemma 1.5 (Compatible rows are distinct).**

$$\forall d \in \mathbb{N},\; \forall u \in Row\left(d\right),\; \forall v \in Row\left(d\right),\; Compatible\left(u, v\right) \Rightarrow u \neq v$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/ExactCheckProtocol.compatible_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every diagonal symbol avoids a mismatch. A row compared with itself therefore fails the last compatibility test.

## References

- Truth anchor: `D5/S0/Computability/ExactCheckProtocol.Compatible`
- Truth anchor: `D5/S0/Computability/ExactCheckProtocol.Family`
- Truth anchor: `D5/S0/Computability/ExactCheckProtocol.Valid`
- Truth anchor: `D5/S0/Computability/ExactCheckProtocol.compatible_ne`
- Truth anchor: `D5/S0/Computability/ExactCheckProtocol.valid_iff_compatible_rows`
