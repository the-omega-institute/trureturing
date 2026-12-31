# What survives deletion of a site?

## Abstract

Deleting any site erases the Fourier frequency. With at least three sites, proper marginals determine the cyclic sector and a simultaneous shift recovers the frequency.

Take m plus one sites of local dimension d. A sector consists of the strings obtained by adding one common residue to every entry of a string starting at zero. The Fourier vectors on each sector have disjoint support from those on other sectors. Within a sector the d frequencies give orthogonal unit vectors by character orthogonality.

**Definition 1.1 (Sector and frequency).**

$$\forall (m: \mathbb{N}), \forall (d: \mathbb{N}), Label\left(m, d\right)=(Fin\left(m\right) \to ZMod\left(d\right))\times ZMod\left(d\right)$$

*Formalization.* `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.Label` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first component lists the offsets from the initial site. The second is the Fourier frequency.

**Definition 1.2 (The finite basis).**

$$\forall (m: \mathbb{N}), \forall (d: \mathbb{N}), \forall [NeZero\left(d\right)], arena\left(m, d\right)=ofFintype\left(Label\left(m, d\right)\right)$$

*Formalization.* `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.arena` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Ordered pairs of different labels represent distinct orthogonal pure states for m and d at least two.

**Definition 1.3 (All one-site partial traces).**

$$\forall (m: \mathbb{N}), \forall (d: \mathbb{N}), \forall [NeZero\left(d\right)], \forall (x: Label\left(m, d\right)), \forall (k: Fin\left(m+1\right)), \forall (i: Fin\left(m+1\right) \to ZMod\left(d\right)), \forall (j: Fin\left(m+1\right) \to ZMod\left(d\right)), deletions\left(x, k, i, j\right)=\sum_{t: ZMod\left(d\right)} (fourierVector\left(snd\left(x\right), cons\left(0, fst\left(x\right)\right), update\left(i, k, t\right)\right)\cdot star\left(fourierVector\left(snd\left(x\right), cons\left(0, fst\left(x\right)\right), update\left(j, k, t\right)\right)\right))$$

*Formalization.* `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.deletions` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Updating the same site in both strings and summing over its common value traces it out. The ignored entries of the row and column indices merely repeat matrix entries. Every smaller marginal follows by further traces. Within one sector any two different strings differ at every site. Thus only diagonal terms survive and the character cancels against its conjugate.

**Definition 1.4 (Joint cyclic correlation).**

$$\forall (m: \mathbb{N}), \forall (d: \mathbb{N}), \forall [NeZero\left(d\right)], \forall (x: Label\left(m, d\right)), shift\left(x\right)=\sum_{i: Fin\left(m+1\right) \to ZMod\left(d\right)} (star\left(fourierVector\left(snd\left(x\right), cons\left(0, fst\left(x\right)\right), i\right)\right)\cdot fourierVector\left(snd\left(x\right), cons\left(0, fst\left(x\right)\right), (\lambda k:Fin\left(m+1\right), i\left(k\right)+1)\right))$$

*Formalization.* `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.shift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The permutation translates every site of the input string by one. On a sector it advances the Fourier argument by the frequency. The expectation is therefore the standard additive character of that frequency. This is a complex unitary correlation. Its value distinguishes all frequencies even in composite dimension.

**Theorem 1.5 (Sharp bound and exact separation criterion).**

$$\forall (m: \mathbb{N}), \forall (d: \mathbb{N}), \forall [NeZero\left(d\right)], (2 \le d) \Rightarrow (\forall (C: Catalog\left(arena\left(m, d\right)\right)), \forall (S: Finset\left(Index\left(C\right)\right)), (\forall (x: Label\left(m, d\right)), \forall (y: Label\left(m, d\right)), (deletions\left(x\right)=deletions\left(y\right)) \Rightarrow (indistinguishable\left(C, S, x, y\right))) \Rightarrow ((d^{m+1}\cdot (d-1) \le escapeNumerator\left(C, S\right)) \land ((0<\frac{(d-1)}{(d^{m+1}-1)}) \land ((\frac{(d-1)}{(d^{m+1}-1)} \le escapeRate\left(C, S\right)) \land (((escapeNumerator\left(C, S\right)=d^{m+1}\cdot (d-1)) \iff (\forall (x: Label\left(m, d\right)), \forall (y: Label\left(m, d\right)), (indistinguishable\left(C, S, x, y\right)) \Rightarrow (fst\left(x\right)=fst\left(y\right)))) \land ((escapeNumerator\left(C, S\right)=d^{m+1}\cdot (d-1)) \Rightarrow (\forall (i: Index\left(C\right)), (escapeNumerator\left(C, insert\left(i, S\right)\right)=0) \iff (\forall (r: Fin\left(m\right) \to ZMod\left(d\right)), \forall (a: ZMod\left(d\right)), \forall (b: ZMod\left(d\right)), (agrees\left(primitives\left(theoremAt\left(C, i\right)\right), (r,a), (r,b)\right)) \Rightarrow (a=b)))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.marginal_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound holds for every number of sites, including one or two, in local dimension at least two. The locality hypothesis permits any processing of the full list of partial traces. Each label has d minus one other frequencies in the same sector. All these ordered pairs escape. Equality excludes exactly the collisions between different sectors. Once equality holds, a further entry removes every remaining pair precisely when its primitives separate each pair of frequencies within each fixed sector. Rates are rational and count ordered distinct pairs.

**Definition 1.6 (Two complementary entries).**

$$\forall (m: \mathbb{N}), \forall (d: \mathbb{N}), \forall [NeZero\left(d\right)], (2 \le m) \Rightarrow ((2 \le d) \Rightarrow ((Index\left(experiment\left(m, d\right)\right)=Bool) \land ((\forall (x: Label\left(m, d\right)), \forall (y: Label\left(m, d\right)), (agrees\left(primitives\left(theoremAt\left(experiment\left(m, d\right), false\right)\right), x, y\right)) \iff (deletions\left(x\right)=deletions\left(y\right))) \land (\forall (x: Label\left(m, d\right)), \forall (y: Label\left(m, d\right)), (agrees\left(primitives\left(theoremAt\left(experiment\left(m, d\right), true\right)\right), x, y\right)) \iff (shift\left(x\right)=shift\left(y\right))))))$$

*Formalization.* `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.experiment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each entry has a single cut given by equality of the displayed readout. The first law identifies equal marginals with equal offsets. To recover one offset, delete a site different from both the initial site and the desired site. The surviving diagonal support fixes their difference. This requires at least three sites. With two sites each single-site marginal is the identity divided by d, independent of both offsets and frequency. The second law evaluates the shift as a character.

**Theorem 1.7 (The cost of removing either entry).**

$$\forall (m: \mathbb{N}), \forall (d: \mathbb{N}), \forall [NeZero\left(d\right)], (2 \le m) \Rightarrow ((2 \le d) \Rightarrow ((escapeNumerator\left(experiment\left(m, d\right), without\left(experiment\left(m, d\right), true\right)\right)=d^{m+1}\cdot (d-1)) \land ((escapeRate\left(experiment\left(m, d\right), without\left(experiment\left(m, d\right), true\right)\right)=\frac{(d-1)}{(d^{m+1}-1)}) \land ((escapeRate\left(experiment\left(m, d\right), fullIndexSet\left(experiment\left(m, d\right)\right)\right)=0) \land ((uniqueCaptureCount\left(experiment\left(m, d\right), true\right)=d^{m+1}\cdot (d-1)) \land ((uniqueCaptureCount\left(experiment\left(m, d\right), false\right)=d^{m+1}\cdot (d^{m}-1)) \land (CatalogIrredundant\left(experiment\left(m, d\right)\right))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.shift_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The marginal entry attains the lower bound. Adding the shift leaves no pair. Keeping only the shift fixes the frequency and permits every other sector, giving the second unique count. Both counts are positive, so each removal strictly increases the escape rate.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.Label`
- Truth anchor: `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.arena`
- Truth anchor: `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.deletions`
- Truth anchor: `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.experiment`
- Truth anchor: `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.marginal_boundary`
- Truth anchor: `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.shift`
- Truth anchor: `D5/S3/Quantum/Entanglement/GHZ/FourierEscape.shift_completion`
- Dependency: [D5/S3/ConceptDynamics/InformationEscape/Laws](../../../ConceptDynamics/InformationEscape/Laws.md)
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/Bipartite](../AbsolutePPT/Bipartite.md)
