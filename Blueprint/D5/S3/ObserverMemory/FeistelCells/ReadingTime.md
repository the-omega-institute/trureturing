# How many ticks determine the private word of the ring cell

## Abstract

An observer who knows the public words and chooses the fluxes wants to determine the private word of the ring cell. With feedback four ticks suffice on every ring, and with a preset flux word five ticks suffice. For three axes the least number is three at n = 000 and four otherwise. For four or more axes the least number with feedback is four and the least preset number is four or five.

**Definition 1.1 (A run whose fluxes are chosen from the public past).**

$$\begin{gathered}\forall V, U, [\operatorname{AddCommGroup}(V)], \forall f : U \to V \to V, \forall r : U \to U, \forall \sigma : \operatorname{List}(V) \to V, \forall s \in V \times V \times U,\\{} \operatorname{play}_{f,r,\sigma}(s)(0) = ([s_{n}, s_{p}], s),\\{} \forall t \in \mathbb{N}, \forall h \in \operatorname{List}(V), \forall x \in V \times V \times U, \operatorname{play}_{f,r,\sigma}(s)(t) = (h, x) \implies\\{} \operatorname{play}_{f,r,\sigma}(s)(t + 1) = ((\operatorname{tick}_{f,r}(\sigma(h))(x))_{n} :: h, \operatorname{tick}_{f,r}(\sigma(h))(x))\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ReadingTime.play` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A run of a Feistel cell is recorded together with the list of the public words seen so far, the most recent word first. The list starts as [n, p]. A strategy sigma computes the next flux from this list, the cell makes a tick with that flux, and the new public word is put in front of the list. The components of a state x are written x_p, x_n and x_u.

**Definition 1.2 (Preset flux words).**

$$\forall V, \forall E : \mathbb{N} \to V, \forall h \in \operatorname{List}(V), \operatorname{preset}(E)(h) = E(\operatorname{length}(h) - 2)$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ReadingTime.preset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

After t ticks the list of public words has t + 2 entries, so this strategy plays E(0), E(1), E(2), ... in turn and ignores what it sees. The subtraction is the one of natural numbers, with value 0 for lists of fewer than two entries; such lists do not occur in a run.

**Definition 1.3 (Determining the private word in a number of ticks).**

$$\begin{gathered}\forall V, U, [\operatorname{AddCommGroup}(V)], \forall f : U \to V \to V, \forall r : U \to U, \forall \sigma : \operatorname{List}(V) \to V, \forall p, n \in V, \forall L \in \mathbb{N},\\{} \operatorname{Resolves}_{f,r}(\sigma, p, n, L) \iff \operatorname{Injective}(u \in U \mapsto \operatorname{fst}(\operatorname{play}_{f,r,\sigma}(p, n, u)(L)))\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ReadingTime.Resolves` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The observer knows p and n and plays the strategy sigma. The private word is determined in L ticks when different private words give different lists of public words after L ticks. The fluxes need not be recorded, because they can be computed from the list.

**Definition 1.4 (A strategy with feedback).**

$$\begin{gathered}\forall d \in \mathbb{N}, \forall a, b, c, x, p \in \operatorname{Bits}(d), \forall h \in \operatorname{List}(\operatorname{Bits}(d)),\\{} \operatorname{feedback}([x, p]) = p,\\{} \forall j \in \mathbb{Z}/d, \operatorname{feedback}([c, b, a, x])(j) = \begin{cases}0 & a(j) = 0,\\{} c(j + 1) & a(j) \neq 0 \land b(j) = 0,\\{} 1 & \text{otherwise}\end{cases},\\{} \operatorname{length}(h) \neq 2 \land \operatorname{length}(h) \neq 4 \implies \operatorname{feedback}(h) = 0\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ReadingTime.feedback` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The strategy plays p at time 0 and the zero word at time 1. At time 2 the list is [c, b, a, p] with a = n_0, b = n_1 and c = n_2, and the flux on the axis j depends on the bits a(j), b(j) of this axis and on the last bit c(j + 1) of the next axis. Later fluxes are zero; the flux of the fourth tick only translates the fourth new public word by a known amount.

**Theorem 1.5 (Four ticks with feedback, five preset ticks).**

$$\begin{gathered}\forall d \in \mathbb{N}, \forall p, n \in \operatorname{Bits}(d),\\{} (\forall E : \mathbb{N} \to \operatorname{Bits}(d), E(0) = p \implies E(1) = 0 \implies E(2) = n \implies E(3) = 0 \implies \operatorname{Resolves}_{\operatorname{gates},\operatorname{turn}}(\operatorname{preset}(E), p, n, 5)) \land\\{} \operatorname{Resolves}_{\operatorname{gates},\operatorname{turn}}(\operatorname{feedback}, p, n, 4)\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ReadingTime.reading_upper_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

The observer knows the public words p and n and wants the private word. On every ring the flux word p, 0, n, 0 followed by any flux determines it in five ticks. The strategy feedback determines it in four ticks.

If a strategy does not separate two private words within L >= 3 ticks, the two runs have the same readings, and by the theorem on two codes with the same readings there is an axis k on which one word has the code 2, the axis k + 1 follows a sequence wave_a, and the axis k + 2 is zero at the times congruent to a - 1. The chosen fluxes make the readings of the axis k + 1 visible: with the fluxes p, 0, n, 0 they are y(1), y(2) + y(0), y(3) + y(1) + y(0) and y(4) + y(2) for y = n(k + 1). For each of the three phases these values are constant on the first three times, so the axis k + 1 carries no cyclic code; it carries the code 2 and shows the bits of the axis k + 2, which are then 1 at a time where they should be 0. With feedback the flux of the third tick is chosen so that the pattern wave_a breaks at time 3 for every phase.

**Theorem 1.6 (The reading time for three axes).**

$$\begin{gathered}\forall p, n \in \operatorname{Bits}(3),\\{} (\forall E : \mathbb{N} \to \operatorname{Bits}(3), E(0) = p \implies E(1) = 0 \implies E(2) = n \implies \operatorname{Resolves}_{\operatorname{gates},\operatorname{turn}}(\operatorname{preset}(E), p, n, 4)) \land\\{} (n = 0 \implies \forall E : \mathbb{N} \to \operatorname{Bits}(3), E(0) = p + 1 \implies E(1) = 1 \implies \operatorname{Resolves}_{\operatorname{gates},\operatorname{turn}}(\operatorname{preset}(E), p, n, 3)) \land\\{} \operatorname{IsLeast}(\{L \in \mathbb{N} \mid \exists \sigma : \operatorname{List}(\operatorname{Bits}(3)) \to \operatorname{Bits}(3), \operatorname{Resolves}_{\operatorname{gates},\operatorname{turn}}(\sigma, p, n, L)\}, \begin{cases}3 & n = 0,\\{} 4 & \text{otherwise}\end{cases}) \land\\{} \operatorname{IsLeast}(\{L \in \mathbb{N} \mid \exists E : \mathbb{N} \to \operatorname{Bits}(3), \operatorname{Resolves}_{\operatorname{gates},\operatorname{turn}}(\operatorname{preset}(E), p, n, L)\}, \begin{cases}3 & n = 0,\\{} 4 & \text{otherwise}\end{cases})\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ReadingTime.readingTime_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

Here 1 denotes the public word 111 and 0 the word 000. For three axes the flux word p, 0, n followed by any flux determines the private word in four ticks. At n = 000 the word p + 111, 111 followed by any flux does it in three ticks. These numbers are the least possible ones, over all strategies with feedback and over all preset words: three ticks for n = 000 and four ticks for the seven other words n, whatever p is. For three axes feedback saves nothing.

For the lower bound a strategy of three ticks is fixed. For n different from 000 one finds an axis k with n(k + 1) = 1 and n(k + 2) = 0, or n = 111. The codes on the axes k + 1 and k + 2 can then be chosen so that these axes show the pattern which hides the code 2 on the axis k for three ticks. The choice is possible although the second flux may depend on the first answer, because there are always two codes with the same first and different second readings. Two ticks never suffice for three axes: of the codes 0, 1, 2 two have equal first and second readings when the next two bits are 1 and 0 at time 1.

**Theorem 1.7 (The reading time for four or more axes).**

$$\begin{gathered}\forall d \in \mathbb{N}, 4 \le d \implies \forall p, n \in \operatorname{Bits}(d),\\{} \operatorname{IsLeast}(\{L \in \mathbb{N} \mid \exists \sigma : \operatorname{List}(\operatorname{Bits}(d)) \to \operatorname{Bits}(d), \operatorname{Resolves}_{\operatorname{gates},\operatorname{turn}}(\sigma, p, n, L)\}, 4) \land\\{} (\operatorname{IsLeast}(\{L \in \mathbb{N} \mid \exists E : \mathbb{N} \to \operatorname{Bits}(d), \operatorname{Resolves}_{\operatorname{gates},\operatorname{turn}}(\operatorname{preset}(E), p, n, L)\}, 4) \lor\\{} \operatorname{IsLeast}(\{L \in \mathbb{N} \mid \exists E : \mathbb{N} \to \operatorname{Bits}(d), \operatorname{Resolves}_{\operatorname{gates},\operatorname{turn}}(\operatorname{preset}(E), p, n, L)\}, 5))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ReadingTime.readingTime_of_four_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

For four or more axes there is no exceptional public word. The least number of ticks over all strategies with feedback is four for every p and n. The least length of a preset word that determines the private word is four or five.

For n = 0 a hidden code needs the pattern 0, 1, 1 on the axis k + 1 and a zero at time 2 on the axis k + 2. The bit of the axis k + 3 at time 1 can be set through its own code, which needs four different axes; this is where three and four axes differ. For three axes k + 3 is the axis k itself.

The two preset values cannot be merged into one. By a finite computation that is not part of the formal statement, the least preset length is four for every n when d = 4, while for d = 5 it is five for n = 10000. So for some public words of a ring with five axes feedback saves a tick.

The two theorems on least numbers of ticks do not cover rings with one or two axes. By a finite computation that is not part of the formal statement, the least number of ticks for two axes is 3, 4, 4, 2 for n = 00, 01, 10, 11, and for one axis it is 3 and 2 for n = 0 and n = 1, whatever p is. Preset words reach the same numbers as strategies with feedback there.

## References

- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingTime.Resolves`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingTime.feedback`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingTime.play`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingTime.preset`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingTime.readingTime_of_four_le`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingTime.readingTime_three`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingTime.reading_upper_bounds`
- Dependency: [D5/S3/ObserverMemory/FeistelCells/Indistinguishability](Indistinguishability.md)
