# The distribution of one public step

## Abstract

One public step of the ring cell adds the reading F(n, u) of the private word to known data. The number of private words with a given reading is a product of powers of two and three governed by the number b of cyclic blocks 10 of n. For a uniform private word, or for a uniform mask in the tick before, the step has d - b(1 - H(1/4)) bits of entropy.

**Definition 1.1 (Cyclic blocks 10).**

$$\forall d \in \mathbb{N}, \forall n \in \operatorname{Bits}(d), \operatorname{blocks}(n) = \lvert \{k \in \mathbb{Z}/d \mid n(k) = 1 \land n(k + 1) = 0\} \rvert$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.blocks` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the word n around the circle of axes. The number of places where a 1 is followed by a 0 is the number of maximal runs of ones, if n is not constant, and 0 if n is constant. It is written b below. For d = 0 the axes are the integers and the number of elements of an infinite set is read as 0; the results of this page are about d >= 1.

**Definition 1.2 (The multiplicity of a reading).**

$$\forall d \in \mathbb{N}, \forall n, v \in \operatorname{Bits}(d), \operatorname{readingCount}(n, v) = \lvert \{u \in \operatorname{Word}(d) \mid \operatorname{gates}(u)(n) = v\} \rvert$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.readingCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number of private words u whose reading F(n, u) at the public word n is v.

**Definition 1.3 (The tick with a mask).**

$$\forall d \in \mathbb{N}, \forall \Delta \in \operatorname{Word}(d), \forall E \in \operatorname{Bits}(d), \operatorname{maskedTick}_{\Delta,E} = \operatorname{tick}_{\operatorname{gates},u \mapsto \operatorname{turn}(k \mapsto \operatorname{xor}(u(k), \Delta(k)))}(E)$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.maskedTick` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A mask Delta is a word of codes. Before the rotation it is added to the private word, on every axis by the bitwise sum xor of the two bits of the codes. The mask of a tick has no influence on the public word made in that tick; it changes the private word used in the next one.

**Definition 1.4 (The entropy of a biased bit).**

$$\operatorname{quarterEntropy} = \frac{\operatorname{binEntropy}(1 / 4)}{\log 2}$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.quarterEntropy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The function binEntropy(p) = -p log p - (1 - p) log(1 - p) is the entropy of a bit that is 1 with probability p, with natural logarithms. Division by log 2 gives bits. The value H(1/4) is about 0.811278.

**Definition 1.5 (The number of bits of a public step).**

$$\forall d \in \mathbb{N}, \forall n \in \operatorname{Bits}(d), \operatorname{stepBits}(n) = d - \operatorname{blocks}(n) (1 - \operatorname{quarterEntropy})$$

*Formalization.* `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.stepBits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A step made at the public word n shows one bit for each axis, reduced by 1 - H(1/4), which is about 0.188722, for each cyclic block 10 of n.

**Theorem 1.6 (The spectrum of the round function).**

$$\begin{gathered}\forall d \in \mathbb{N}, [\operatorname{NeZero}(d)], \forall n \in \operatorname{Bits}(d),\\{} (\forall v \in \operatorname{Bits}(d), \operatorname{readingCount}(n, v) = 2^{d - \operatorname{blocks}(n)} \cdot 3^{\operatorname{blocks}(n) - \lvert \{k \in \mathbb{Z}/d \mid n(k + 1) = 1 \land n(k + 2) = 0 \land v(k) = 0\} \rvert}) \land\\{} (\forall i \in \mathbb{N}, i \le \operatorname{blocks}(n) \implies \lvert \{v \in \operatorname{Bits}(d) \mid \operatorname{readingCount}(n, v) = 2^{d - \operatorname{blocks}(n)} \cdot 3^{\operatorname{blocks}(n) - i}\} \rvert =\\{} 2^{d - \operatorname{blocks}(n)} \operatorname{choose}(\operatorname{blocks}(n), i))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.reading_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Among the 4^d private words exactly 2^(d - b) 3^(b - i) have the reading v at n. Here b is the number of cyclic blocks 10 of n and i is the number of axes k with n(k + 1) = 1, n(k + 2) = 0 and v(k) = 0. For every i from 0 to b exactly 2^(d - b) C(b, i) words v have this multiplicity, where C(b, i) is the binomial coefficient.

The axes are independent. On an axis whose two neighbours show (0, 0), (0, 1) or (1, 1) the four gates 0, 1, y, 1 + yz take the value 1 twice and the value 0 twice. If the neighbours show (1, 0), three gates give 1 and one gives 0. The multiplicity of v is the product over all axes, and there are b axes of the second kind. Every reading occurs, since no factor is zero.

Example. For three axes a word n that is not constant has exactly one cyclic block 10. If n is 000 or 111, then b = 0 and each of the eight readings is taken by eight of the 64 private words. For the six other words n one has b = 1: four readings are taken four times and four readings are taken twelve times.

**Theorem 1.7 (The next public step under masks).**

$$\begin{gathered}\forall d \in \mathbb{N}, [\operatorname{NeZero}(d)],\\{} (\forall u \in \operatorname{Word}(d), \operatorname{Bijective}(\Delta \in \operatorname{Word}(d) \mapsto \operatorname{turn}(k \mapsto \operatorname{xor}(u(k), \Delta(k))))) \land\\{} (\forall s \in \operatorname{State}(d), \forall E, E' \in \operatorname{Bits}(d), \forall \Delta' \in \operatorname{Word}(d), \forall n' \in \operatorname{Bits}(d), n' = s_{p} + \operatorname{gates}(s_{u})(s_{n}) + E \implies\\{} (\forall v \in \operatorname{Bits}(d), \lvert \{\Delta \in \operatorname{Word}(d) \mid (\operatorname{maskedTick}_{\Delta',E'}(\operatorname{maskedTick}_{\Delta,E}(s)))_{n} = v\} \rvert = \operatorname{readingCount}(n', v - (s_{n} + E'))) \land\\{} (\forall i \in \mathbb{N}, i \le \operatorname{blocks}(n') \implies\\{} \lvert \{v \in \operatorname{Bits}(d) \mid \lvert \{\Delta \in \operatorname{Word}(d) \mid (\operatorname{maskedTick}_{\Delta',E'}(\operatorname{maskedTick}_{\Delta,E}(s)))_{n} = v\} \rvert = 2^{d - \operatorname{blocks}(n')} \cdot 3^{\operatorname{blocks}(n') - i}\} \rvert =\\{} 2^{d - \operatorname{blocks}(n')} \operatorname{choose}(\operatorname{blocks}(n'), i)))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.masked_reading_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a state s and make two ticks with masks Delta and Delta' and fluxes E and E'. The public word after the first tick is n' = s_p + F(s_n, s_u) + E, whatever the mask is. As the mask Delta runs over all 4^d words, the private word after the first tick runs over all words exactly once. So the public word after the second tick is v for as many masks as there are private words with the reading v - (s_n + E') at n', and its distribution has the spectrum of the round function at n'.

A mask of one tick therefore becomes visible only one tick later, and as much of it is visible as of a private word chosen at random.

**Theorem 1.8 (The entropy of a reading).**

$$\begin{gathered}\forall d \in \mathbb{N}, [\operatorname{NeZero}(d)],\\{} \operatorname{quarterEntropy} = 2 - \frac{3}{4} \log_{2} 3 \land\\{} (\forall n \in \operatorname{Bits}(d), (\forall c \in \operatorname{Bits}(d), \operatorname{shannonEntropy}(v \in \operatorname{Bits}(d) \mapsto \frac{\operatorname{readingCount}(n, v - c)}{4^{d}}) = \operatorname{stepBits}(n) \log 2) \land\\{} \sum_{u \in \operatorname{Word}(d)} \log(\operatorname{readingCount}(n, \operatorname{gates}(u)(n))) = 4^{d} (2 d \log 2 - \operatorname{stepBits}(n) \log 2))\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.entropy_reading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The function shannonEntropy of a weight w is the sum of -w(v) log w(v) with natural logarithms. For a uniform private word the reading at n has d - b(1 - H(1/4)) bits of entropy, and a translation by a known word c does not change this. The second clause gives the mean over all private words of the logarithm of the number of words that share the reading: this is the number of nats about u that stay hidden after the reading is known, and it adds up with the entropy of the reading to log 4^d = 2 d log 2.

The reading is a family of independent bits, d - b of them fair and b of them equal to 1 with probability 3/4. Entropies of independent bits add. The value H(1/4) = 2 - (3/4) log_2 3 follows from log 4 = 2 log 2.

## References

- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.blocks`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.entropy_reading`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.maskedTick`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.masked_reading_spectrum`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.quarterEntropy`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.readingCount`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.reading_spectrum`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.stepBits`
- Dependency: [D5/S3/Entropy/MaxEntropy](../../Entropy/MaxEntropy.md)
- Dependency: [D5/S3/ObserverMemory/FeistelCells/Indistinguishability](Indistinguishability.md)
