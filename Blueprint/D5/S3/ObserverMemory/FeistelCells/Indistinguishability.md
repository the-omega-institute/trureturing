# Distinguishability of the states of a Feistel cell

## Abstract

A Feistel cell shows two words of a group and keeps a private word that selects its round function. When every flux can be played, two states give the same readouts for ever exactly if the shown words agree, the round functions agree at the current word, and they agree as functions at every later time. The ring cell with the gates 0, 1, y and 1 + yz separates any two different states by at most two fluxes.

**Definition 1.1 (One tick of a Feistel cell).**

$$\begin{gathered}\forall V, U, [\operatorname{AddCommGroup}(V)], \forall f : U \to V \to V, \forall r : U \to U, \forall E, p, n \in V, \forall u \in U,\\{} \operatorname{tick}_{f,r}(E)(p, n, u) = (n, p + f(u)(n) + E, r(u))\end{gathered}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.tick` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Michael Luby; Charles Rackoff (1988). *How to Construct Pseudorandom Permutations from Pseudorandom Functions*. DOI: [10.1137/0217022](https://doi.org/10.1137/0217022). URL: <https://doi.org/10.1137/0217022>.

*Commentary.*

A state (p, n, u) of the cell consists of two public words p and n in an abelian group V and a private word u in a set U. The private word selects a round function f(u) from V to V. A tick with flux E moves n to the place of p, puts p + f(u)(n) + E in the place of n, and replaces u by r(u).

For a vector space over the field with two elements this is the round (L, R) to (R, L + F(R)) of a Feistel permutation, with an input letter E added and a round function that changes with the private word. For a fixed private word the pair (p, n) can be recovered from the next pair, whatever the round functions are.

**Definition 1.2 (The public part of a state).**

$$\forall V, U, \forall p, n \in V, \forall u \in U, \operatorname{output}(p, n, u) = (p, n)$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.output` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The readout of a state consists of its two public words. After t ticks the readout is the pair of the last two words of the public sequence p, n_0, n_1, ..., n_t, where n_0 = n.

**Theorem 1.3 (The indistinguishable states of a Feistel cell).**

$$\begin{gathered}\forall V, U, [\operatorname{AddCommGroup}(V)], \forall f : U \to V \to V, \forall r : U \to U,\\{} \forall (p, n, u), (p', n', u') \in V \times V \times U,\\{} \operatorname{controlledBehavior}(\operatorname{tick}_{f,r},\operatorname{output})(p, n, u) = \operatorname{controlledBehavior}(\operatorname{tick}_{f,r},\operatorname{output})(p', n', u') \iff\\{} (p, n) = (p', n') \land f(u)(n) = f(u')(n') \land (\forall t \in \mathbb{N}, 1 \le t \implies f(r^{t}(u)) = f(r^{t}(u')))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.controlledBehavior_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

The function controlledBehavior(tick, output)(s) assigns to every finite word of fluxes the readout that the state s shows after it. Two states with the same function cannot be told apart by any experiment that chooses fluxes and looks at the public words. The theorem describes this relation for all abelian groups V, all sets U, all round functions f and all private updates r: the public words agree, the two round functions have the same value at the current word n, and from the first tick on they are equal as functions on V.

If the three conditions hold, induction on the length of the flux word shows that both runs have the same public words. For the converse, the readout after no tick and after one tick gives the first two conditions. For t >= 1 let x be any element of V. The flux of the tick before time t can be chosen so that the public word at time t is x in the first run; the second run has the same public words so far, so it is at x as well. The next readout then compares f(r^t(u))(x) with f(r^t(u'))(x). The current word n is given and cannot be chosen, which is why the condition at time 0 concerns one value and the later conditions concern the whole function.

**Theorem 1.4 (Minimal Feistel cells).**

$$\begin{gathered}\forall V, U, [\operatorname{AddCommGroup}(V)], \forall f : U \to V \to V, \forall r : U \to U,\\{} \operatorname{Injective}(r) \implies (\operatorname{Injective}(\operatorname{controlledBehavior}(\operatorname{tick}_{f,r},\operatorname{output})) \iff\\{} \operatorname{Injective}(u \mapsto (t \in \mathbb{N} \mapsto f(r^{t}(u)))))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.injective_controlledBehavior_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

A machine is minimal, or reduced, when different states have different behaviours. For an injective private update the Feistel cell is minimal exactly if the sequence f(u), f(r(u)), f(r^2(u)), ... of round functions determines u. Neither V nor U needs to be finite.

If two different private words have equal sequences, the states (0, 0, u) and (0, 0, u') have the same behaviour. Conversely let the sequences determine the word and let two states have the same behaviour. Then the public words agree and the round functions of u and u' agree from time 1 on. Hence the sequences of r(u) and r(u') agree from time 0 on, so r(u) = r(u'), and u = u' because r is injective.

The criterion for two states compares the round functions at time 0 only at the present word n, and as functions only from time 1 on. The injectivity of r carries agreement from time 1 on back to time 0, and it cannot be dropped. Take one public bit, two private words with f_0 = 0 and f_1(n) = n, and let r send both words to 0. The sequence determines the private word, but at n = 0 the two private words have the same behaviour.

**Definition 1.5 (Public words of the ring cell).**

$$\forall d \in \mathbb{N}, \operatorname{Bits}(d) = (\mathbb{Z}/d \to \mathbb{Z}/2)$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.Bits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The axes of the ring cell are the residues k modulo d, arranged in a circle. A public word has one bit on every axis, and public words are added bitwise.

**Definition 1.6 (Private words of the ring cell).**

$$\forall d \in \mathbb{N}, \operatorname{Word}(d) = (\mathbb{Z}/d \to \{0, 1, 2, 3\})$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.Word` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A private word has one of the four codes 0, 1, 2, 3 on every axis.

**Definition 1.7 (States of the ring cell).**

$$\forall d \in \mathbb{N}, \operatorname{State}(d) = \operatorname{Bits}(d) \times \operatorname{Bits}(d) \times \operatorname{Word}(d)$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.State` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A state s is a triple (p, n, u) of two public words and a private word. Its components are written s_p, s_n and s_u below. There are 16^d states for d >= 1. For d = 3 these are the 4096 states of a cell with twelve bits.

**Definition 1.8 (The four gates).**

$$\forall m \in \{0, 1, 2, 3\}, \forall y, z \in \mathbb{Z}/2, \operatorname{gate}(m)(y, z) = \begin{cases}0 & m = 0,\\{} 1 & m = 1,\\{} y & m = 2,\\{} 1 + y z & m = 3\end{cases}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.gate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A code selects a function of two bits y and z: the constants 0 and 1, the first bit, or the negated product. The four functions are different.

**Definition 1.9 (The rotation of the codes).**

$$\operatorname{rot}(0) = 1, \quad \operatorname{rot}(1) = 3, \quad \operatorname{rot}(2) = 2, \quad \operatorname{rot}(3) = 0$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.rot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rotation moves the codes 0, 1, 3 in a cycle of length three and fixes the code 2. An axis with the code 2 always shows its neighbour; an axis with another code runs through the gates 0, 1 and 1 + yz.

**Definition 1.10 (The round function of the ring cell).**

$$\forall d \in \mathbb{N}, \forall u \in \operatorname{Word}(d), \forall n \in \operatorname{Bits}(d), \forall k \in \mathbb{Z}/d, \operatorname{gates}(u)(n)(k) = \operatorname{gate}(u(k))(n(k + 1), n(k + 2))$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.gates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On the axis k the gate with the code u(k) reads the bits of the next two axes. The value gates(u)(n) is written F(n, u) and is called the reading of the private word u at n.

**Definition 1.11 (The private update of the ring cell).**

$$\forall d \in \mathbb{N}, \forall u \in \operatorname{Word}(d), \forall k \in \mathbb{Z}/d, \operatorname{turn}(u)(k) = \operatorname{rot}(u(k))$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.turn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every code is rotated at every tick. The third iterate of this map is the identity.

**Definition 1.12 (The tick of the ring cell).**

$$\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d), \operatorname{ringTick}_{E} = \operatorname{tick}_{\operatorname{gates},\operatorname{turn}}(E) : \operatorname{State}(d) \to \operatorname{State}(d)$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.ringTick` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With flux E the state (p, n, u) goes to (n, p + F(n, u) + E, turn(u)). The public words of a run therefore satisfy n_(t+1) = n_(t-1) + F(n_t, u_t) + E_t with n_(-1) = p.

**Theorem 1.13 (The ring cell is observable).**

$$\begin{gathered}\forall d \in \mathbb{N},\\{} (\forall s, s' \in \operatorname{State}(d), s \neq s' \implies \exists \ell \in \mathbb{N}, \ell \le 2 \land \operatorname{distinguishesAtDepth}(\operatorname{ringTick}, \operatorname{output}, (s, s'), \ell)) \land\\{} \operatorname{Injective}(\operatorname{controlledBehavior}(\operatorname{ringTick}, \operatorname{output})) \land\\{} (\forall \alpha : \operatorname{State}(d) \to \operatorname{State}(d), (\forall s \in \operatorname{State}(d), \operatorname{output}(\alpha(s)) = \operatorname{output}(s)) \implies\\{} (\forall E \in \operatorname{Bits}(d), \forall s \in \operatorname{State}(d), \alpha(\operatorname{ringTick}_{E}(s)) = \operatorname{ringTick}_{E}(\alpha(s))) \implies \alpha = \operatorname{id})\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.ringCell_observable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

The relation distinguishesAtDepth(F, q, (s, s'), l) says that some input word of length l leads the two states to different readouts. The theorem has three clauses, for every number d of axes. Two different states are separated by a flux word of length at most two. Hence different states have different behaviours and the cell is minimal. Finally, a map of the states to themselves that keeps the public words and commutes with the tick of every flux is the identity; the map is not assumed to be bijective.

The gates 0, 1, y, 1 + yz are four different functions of two bits, and the bits y, z of an axis can take all values, so a private word is determined by its round function; for d = 1 both bits are the same bit y, and 0, 1, y, 1 + y are still different. If two states show the same words and have different private words, the rotated words differ as well, because the rotation is a bijection. Then a first flux moves the public word to a place where the two round functions differ, and the second tick shows the difference. For the last clause, a state and its image under such a map have the same behaviour, so they are equal.

For d = 0 the residues modulo d are the integers, and the statement concerns an infinite chain of axes.

**Definition 1.14 (The sequence of period three).**

$$\forall a, t \in \mathbb{Z}/3, \operatorname{wave}_{a}(t) = \begin{cases}0 & t = a,\\{} 1 & \text{otherwise}\end{cases}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.wave` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

As a function of time modulo three the sequence is 0 at the phase a and 1 at the two other residues. The class of a natural number t modulo three is written [t]_3 below.

**Definition 1.15 (The three cyclic codes).**

$$\operatorname{cyc}(0) = 0, \quad \operatorname{cyc}(1) = 3, \quad \operatorname{cyc}(2) = 1$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.cyc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The code cyc(a) is the code at time 0 of the axis whose rotating code is 0 at the times congruent to a, 1 at the times congruent to a + 1 and 3 at the times congruent to a + 2 modulo three.

**Theorem 1.16 (The orbits of the codes).**

$$\begin{gathered}(\forall t \in \mathbb{N}, \operatorname{rot}^{t}(2) = 2) \land (\forall a \in \mathbb{Z}/3, \forall t \in \mathbb{N}, \operatorname{rot}^{t}(\operatorname{cyc}(a)) = \operatorname{cyc}(a - [t]_{3})) \land\\{} (\forall m \in \{0, 1, 2, 3\}, m = 2 \lor \exists a \in \mathbb{Z}/3, m = \operatorname{cyc}(a)) \land (\forall a \in \mathbb{Z}/3, \operatorname{cyc}(a) \neq 2) \land\\{} (\forall d \in \mathbb{N}, \forall E \in \operatorname{Bits}(d), \forall s \in \operatorname{State}(d), \forall t \in \mathbb{N}, \forall k \in \mathbb{Z}/d, (\operatorname{ringTick}_{E}^{t}(s))_{u}(k) = \operatorname{rot}^{t}(s_{u}(k)))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.code_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rotation fixes the code 2 and lowers the phase of a cyclic code by one at each step. Every code is 2 or one of the three cyclic codes, and these are different from 2. The last clause says that the private codes of the ring cell do not depend on the public words: under a constant flux the code on the axis k after t ticks is the t-fold rotation of the code at the start.

The first four clauses are checked on the four codes and the three phases, using that the rotation has period three. The last one is an induction on t.

**Theorem 1.17 (Two codes with the same readings).**

$$\begin{gathered}\forall W \subseteq \mathbb{N}, (\forall i \in \mathbb{N}, i < 3 \implies i \in W) \implies\\{} \forall y, z : \mathbb{N} \to \mathbb{Z}/2, \forall m, m' \in \{0, 1, 2, 3\}, m \neq m' \implies\\{} ((\forall t \in W, \operatorname{gate}(\operatorname{rot}^{t}(m))(y(t), z(t)) = \operatorname{gate}(\operatorname{rot}^{t}(m'))(y(t), z(t))) \iff\\{} \exists a \in \mathbb{Z}/3, (\forall t \in W, y(t) = \operatorname{wave}_{a}([t]_{3})) \land (\forall t \in W, [t]_{3} = a - 1 \implies z(t) = 0) \land\\{} ((m = 2 \land m' = \operatorname{cyc}(a)) \lor (m = \operatorname{cyc}(a) \land m' = 2)))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.two_wave_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let y(t) and z(t) be the bits that an axis sees on the next two axes at time t, and let two different codes m and m' be given at time 0. Both codes rotate. The theorem describes when they give equal readings at all times of a set W that contains 0, 1 and 2: one of them is the code 2, the other is a cyclic code cyc(a), the first neighbour follows the sequence wave_a on W, and the second neighbour is 0 at the times of W congruent to a - 1.

Two different cyclic codes read 0 and 1 at one of three consecutive times, so they are separated. The code 2 reads y(t), and cyc(a) reads 0, 1 and 1 + y(t)z(t) at the times congruent to a, a + 1 and a + 2. Equality at the third kind of time says y(t) = 1 + y(t)z(t), which means y(t) = 1 and z(t) = 0. This is the only way in which a run can hide a code, and the results on reading times and on constant fluxes start from it.

## References

- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.Bits`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.State`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.Word`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.code_orbits`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.controlledBehavior_eq_iff`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.cyc`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.gate`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.gates`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.injective_controlledBehavior_iff`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.output`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.ringCell_observable`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.ringTick`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.rot`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.tick`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.turn`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.two_wave_iff`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/Indistinguishability.wave`
- Dependency: [D5/S3/ObserverMemory/Algorithms/ControlledDistinguishingDepth](../Algorithms/ControlledDistinguishingDepth.md)
