# Constant flux: which states have the same public record

## Abstract

Under a constant flux the ring cell runs without any choice, and different private words can stay hidden for ever. This happens only by exchanging the code 2 with one cyclic code on ambiguous axes. Ambiguity of an axis can be read off the public orbit, no two adjacent axes are ambiguous, and the states with a given record are indexed by the subsets of the ambiguous axes.

**Definition 1.1 (States with the same record).**

$$\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d), \forall s, s' \in \operatorname{State}(d), \operatorname{SameRecord}_{E}(s, s') \iff \operatorname{controlledBehavior}((x \in \operatorname{Unit} \mapsto \operatorname{ringTick}_{E}), \operatorname{output})(s) = \operatorname{controlledBehavior}((x \in \operatorname{Unit} \mapsto \operatorname{ringTick}_{E}), \operatorname{output})(s')$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.SameRecord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Under a constant flux E the cell is a machine with a single input letter, so an input word is only a number of ticks. Two states have the same record when their public words agree after every number of ticks.

**Definition 1.2 (An ambiguous axis).**

$$\begin{gathered}\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d), \forall s \in \operatorname{State}(d), \forall k \in \mathbb{Z}/d, \forall a \in \mathbb{Z}/3,\\{} \operatorname{AmbiguousAt}_{E}(s, k, a) \iff (\forall t \in \mathbb{N}, (\operatorname{ringTick}_{E}^{t}(s))_{n}(k + 1) = \operatorname{wave}_{a}([t]_{3})) \land\\{} (\forall t \in \mathbb{N}, [t]_{3} = a - 1 \implies (\operatorname{ringTick}_{E}^{t}(s))_{n}(k + 2) = 0) \land\\{} (s_{u}(k) = 2 \lor s_{u}(k) = \operatorname{cyc}(a))\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.AmbiguousAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The axis k of the state s is ambiguous with phase a when three conditions hold along the orbit of s: the public bit of the axis k + 1 is the sequence wave_a, the public bit of the axis k + 2 is 0 at all times congruent to a - 1 modulo three, and the code on the axis k is 2 or cyc(a). Under the first two conditions the codes 2 and cyc(a) give the same readings for ever.

**Definition 1.3 (The set of ambiguous axes).**

$$\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d), \forall s \in \operatorname{State}(d), \operatorname{ambiguousAxes}_{E}(s) = \{k \in \mathbb{Z}/d \mid \exists a \in \mathbb{Z}/3, \operatorname{AmbiguousAt}_{E}(s, k, a)\}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.ambiguousAxes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The phase of an ambiguous axis is unique, because it is the residue at which the next axis shows a zero.

**Theorem 1.4 (Equal records mean exchanged codes).**

$$\begin{gathered}\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d), \forall s, s' \in \operatorname{State}(d), \operatorname{SameRecord}_{E}(s, s') \iff \operatorname{output}(s) = \operatorname{output}(s') \land\\{} (\forall k \in \mathbb{Z}/d, s'_{u}(k) = s_{u}(k) \lor \exists a \in \mathbb{Z}/3, \operatorname{AmbiguousAt}_{E}(s, k, a) \land\\{} ((s_{u}(k) = 2 \land s'_{u}(k) = \operatorname{cyc}(a)) \lor (s_{u}(k) = \operatorname{cyc}(a) \land s'_{u}(k) = 2)))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.sameRecord_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

Two states have the same public record under the flux E exactly if their public words agree at the start and on every axis the codes are equal, or the axis is ambiguous for the first state and the codes are 2 and the cyclic code of its phase, in either order.

Equal records mean equal readings at all times along the same public orbit, axis by axis. The theorem on two codes with the same readings, applied to all natural times, gives the description. Conversely such an exchange does not change any reading, so by induction on time it does not change the public orbit.

**Definition 1.5 (The phase read from two public words).**

$$\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d), \forall s \in \operatorname{State}(d), \forall k \in \mathbb{Z}/d, \operatorname{phase}_{E}(s, k) = \begin{cases}0 & s_{n}(k + 1) = 0,\\{} 1 & s_{n}(k + 1) \neq 0 \land (\operatorname{ringTick}_{E}(s))_{n}(k + 1) = 0,\\{} 2 & \text{otherwise}\end{cases}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.phase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On an ambiguous axis the next axis is zero at exactly one residue of time modulo three. This function finds it from the public bits at the times 0 and 1. For other axes the value has no meaning.

**Definition 1.6 (Exchanging the codes on a set of axes).**

$$\begin{gathered}\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d), \forall s \in \operatorname{State}(d), \forall B \subseteq \mathbb{Z}/d,\\{} \operatorname{exchange}_{E}(s, B) = (s_{p}, s_{n}, k \mapsto \begin{cases} \operatorname{cyc}(\operatorname{phase}_{E}(s, k)) & k \in B \land s_{u}(k) = 2,\\{} 2 & k \in B \land s_{u}(k) \neq 2,\\{} s_{u}(k) & \neg (k \in B)\end{cases})\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.exchange` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The public words are kept. On the axes of B the code 2 is replaced by the cyclic code of the phase and every other code is replaced by 2. On the other axes nothing changes.

**Theorem 1.7 (The number of states with a given record).**

$$\begin{gathered}\forall d \in \mathbb{N}, [\operatorname{NeZero}(d)], \forall E \in \operatorname{Bits}(d), \forall s \in \operatorname{State}(d),\\{} \lvert \{s' \in \operatorname{State}(d) \mid \operatorname{SameRecord}_{E}(s, s')\} \rvert = 2^{\lvert \operatorname{ambiguousAxes}_{E}(s) \rvert}\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.ncard_sameRecord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

For a ring with at least one axis the number of states with the record of s is a power of two, and the exponent is the number of ambiguous axes of s. The observer of a constant flux therefore misses exactly one bit for each ambiguous axis. The count follows from the bijection of the theorem on the classes below.

**Theorem 1.8 (Ambiguity can be read off the public orbit).**

$$\begin{gathered}\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d), \forall s \in \operatorname{State}(d), \forall k \in \mathbb{Z}/d, \forall a \in \mathbb{Z}/3,\\{} \operatorname{AmbiguousAt}_{E}(s, k, a) \iff (\forall t \in \mathbb{N}, (\operatorname{ringTick}_{E}^{t}(s))_{n}(k + 1) = \operatorname{wave}_{a}([t]_{3})) \land\\{} (\forall t \in \mathbb{N}, [t]_{3} = a - 1 \implies (\operatorname{ringTick}_{E}^{t}(s))_{n}(k + 2) = 0) \land\\{} (\forall t \in \mathbb{N}, (\operatorname{ringTick}_{E}^{t + 1}(s))_{n}(k) + (\operatorname{ringTick}_{E}^{t}(s))_{p}(k) = \operatorname{wave}_{a}([t]_{3}) + E(k))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.ambiguousAt_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The definition of an ambiguous axis mentions the private code. Given the two conditions on the neighbouring axes, that condition is equivalent to a recursion for the public bit of the axis k itself: the bit after the tick t plus the bit before it is wave_a(t) plus the bit E(k) of the flux. So an observer who sees the whole public orbit knows which axes are ambiguous and with which phase.

By the rule of the cell the left side is the reading of the axis k plus E(k). The code 2 and the code cyc(a) both read wave_a(t). A cyclic code with another phase differs from wave_a at one of the times 0, 1, 2, whatever the bits of the second neighbour are.

The condition on the bit of the axis k cannot be dropped, as a finite computation outside the formal statement shows: for d = 3, E = 000, p = 101, n = 011 and the codes (0, 1, 3) the first two conditions hold on all three axes, and no other state has the same record.

**Theorem 1.9 (The classes of states with the same record).**

$$\begin{gathered}\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d),\\{} (\forall s \in \operatorname{State}(d), \operatorname{BijOn}(B \mapsto \operatorname{exchange}_{E}(s, B), \mathcal{P}(\operatorname{ambiguousAxes}_{E}(s)), \{s' \in \operatorname{State}(d) \mid \operatorname{SameRecord}_{E}(s, s')\})) \land\\{} (\forall s, s' \in \operatorname{State}(d), \operatorname{SameRecord}_{E}(s, s') \implies \operatorname{ambiguousAxes}_{E}(s) = \operatorname{ambiguousAxes}_{E}(s')) \land\\{} (\forall s \in \operatorname{State}(d), \forall k \in \mathbb{Z}/d, k \in \operatorname{ambiguousAxes}_{E}(s) \implies \neg (k + 1 \in \operatorname{ambiguousAxes}_{E}(s))) \land\\{} \lvert \operatorname{ControlledCompletion}((x \in \operatorname{Unit} \mapsto \operatorname{ringTick}_{E}), \operatorname{output}) \rvert = \lvert \{s \in \operatorname{State}(d) \mid \forall k \in \operatorname{ambiguousAxes}_{E}(s), s_{u}(k) = 2\} \rvert\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.sameRecord_classes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

The classes of the relation of equal records are described completely. The states with the record of s arise from s by exchanging the codes on a set B of ambiguous axes, and different sets give different states. All states of a class have the same ambiguous axes. Two cyclically adjacent axes are never both ambiguous, so the ambiguous axes form an independent set of the cycle. The last clause counts the classes: each class contains exactly one state with the code 2 on all its ambiguous axes. The set ControlledCompletion consists of the states modulo equal records and is the state set of the smallest machine with the same records.

If the axis k is ambiguous with phase a, the axis k + 1 follows wave_a. The sum of wave_a over three consecutive times is 0, so the recursion of the cell gives the reading wave_a(t) + E(k + 1) on the axis k + 1. If this axis were ambiguous with phase b, its reading would be the bit wave_b(t) of the axis k + 2. This forces b = a, and then the axis k + 2 is 1 at the times congruent to a - 1, where the ambiguity of k requires 0.

The bound on the number of ambiguous axes is reached for small rings by a finite computation outside the formal statement: for d = 4 and E = 0000 there are records shared by four states.

**Theorem 1.10 (Hidden symmetries of one tick).**

$$\begin{gathered}\forall d \in \mathbb{N}, [\operatorname{NeZero}(d)], \forall E \in \operatorname{Bits}(d),\\{} (\exists \alpha : \operatorname{State}(d) \to \operatorname{State}(d), \alpha \neq \operatorname{id} \land (\forall s \in \operatorname{State}(d), \operatorname{output}(\alpha(s)) = \operatorname{output}(s)) \land\\{} (\forall s \in \operatorname{State}(d), \alpha(\operatorname{ringTick}_{E}(s)) = \operatorname{ringTick}_{E}(\alpha(s)))) \iff\\{} (\exists s, s' \in \operatorname{State}(d), s \neq s' \land \operatorname{SameRecord}_{E}(s, s'))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.exists_commuting_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A map of the states that keeps the public words and commutes with the tick of the one flux E is a symmetry that an observer of this flux cannot notice. Such a map different from the identity exists exactly if two different states have the same record. The map is not assumed to be bijective.

A state and its image under such a map have the same record, which gives one direction. For the other direction one exchanges the codes on all ambiguous axes of every state. The tick is a bijection of a finite set, so every orbit returns to its start, and ambiguity at the next state implies ambiguity at the present one. Hence the set of ambiguous axes is constant along an orbit, and the exchange commutes with the tick.

## References

- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.AmbiguousAt`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.SameRecord`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.ambiguousAt_iff`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.ambiguousAxes`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.exchange`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.exists_commuting_iff`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.ncard_sameRecord`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.phase`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.sameRecord_classes`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ConstantFlux.sameRecord_iff`
- Dependency: [D5/S3/ObserverMemory/FeistelCells/Indistinguishability](Indistinguishability.md)
