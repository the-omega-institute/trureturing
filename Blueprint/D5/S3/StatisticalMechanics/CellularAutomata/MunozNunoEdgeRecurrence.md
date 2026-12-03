# Recurrence on the Muñoz–Nuño edge p = 1

## Abstract

Recurrence classes for the synchronous Muñoz–Nuño automaton at p = 1.

The ring has length L = n + 1. Arithmetic on sites is modulo L. The Boolean values false and true are written 0 and 1.

**Definition 1.1 (Sites of the ring).**

$$\operatorname{Site}\left(n\right) = \operatorname{Fin}\left(n + 1\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Site` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Sites of the ring

**Definition 1.2 (Binary configurations).**

$$\operatorname{Config}\left(n\right) = \operatorname{Fin}\left(n + 1\right) \to \operatorname{Bool}$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Config` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Binary configurations

**Definition 1.3 (Next site).**

$$\operatorname{next}\left(i\right) = i + 1$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.next` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Next site

**Definition 1.4 (Previous site).**

$$\operatorname{prev}\left(i\right) = i - 1$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.prev` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Previous site

**Definition 1.5 (Local kernel at p = 1).**

$$\begin{aligned}\operatorname{kernel}\left(r, a, d, c, b\right) = r\quad a = c, b = a\\\operatorname{kernel}\left(r, a, d, c, b\right) = 1 - r\quad a = c, b \ne a\\\operatorname{kernel}\left(r, a, d, c, b\right) = 1\quad a \ne c, b = d\\\operatorname{kernel}\left(r, a, d, c, b\right) = 0\quad a \ne c, b \ne d\end{aligned}$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.kernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

If the two old neighbours agree, the site takes their bit with probability r and the other bit with probability 1 − r. If they disagree, it keeps its old bit.

**Definition 1.6 (Synchronous transition matrix).**

$$\operatorname{transition}\left(r, x, y\right) = \prod_{i \in \operatorname{Fin}\left(n + 1\right)}\operatorname{kernel}\left(r, x\left(\operatorname{prev}\left(i\right)\right), x\left(i\right), x\left(\operatorname{next}\left(i\right)\right), y\left(i\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.transition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Every factor uses the same input configuration, as in equations (1)–(2).

**Definition 1.7 (Allowed synchronous moves).**

$$\operatorname{Edge}\left(x, y\right) \iff \forall i: \operatorname{Fin}\left(n + 1\right), x\left(\operatorname{prev}\left(i\right)\right) \ne x\left(\operatorname{next}\left(i\right)\right) \longrightarrow y\left(i\right) = x\left(i\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Edge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Allowed synchronous moves

**Definition 1.8 (Frozen configurations).**

$$\operatorname{Frozen}\left(x\right) \iff \forall i: \operatorname{Fin}\left(n + 1\right), x\left(\operatorname{prev}\left(i\right)\right) \ne x\left(\operatorname{next}\left(i\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Frozen` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Frozen configurations

**Definition 1.9 (Absorbing configurations).**

$$\operatorname{Absorbing}\left(r, x\right) \iff \forall y: \operatorname{Config}\left(n\right), 0<\operatorname{transition}\left(r, x, y\right) \longrightarrow y = x$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Absorbing` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Absorbing configurations

**Definition 1.10 (Constant consensus).**

$$\operatorname{consensus}\left(n, b\right)\left(i\right) = b$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.consensus` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Constant consensus

**Definition 1.11 (Rotations of repeated 0011).**

$$\operatorname{rotation}\left(n, s\right)\left(i\right) = 1 \iff 2 \leq \operatorname{mod}\left(\operatorname{val}\left(i\right) + \operatorname{val}\left(s\right), 4\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.rotation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Rotations of repeated 0011

**Definition 1.12 (Positive reachability).**

$$\operatorname{PositiveReach}\left(r\right) = \operatorname{ReflexiveTransitiveClosure}\left((x,y) \mapsto 0<\operatorname{transition}\left(r, x, y\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.PositiveReach` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Paths may have length zero.

**Definition 1.13 (Communicating class of a configuration).**

$$\operatorname{communicatingClass}\left(r, x\right) = \{y \in \operatorname{Config}\left(n\right) \mid \operatorname{PositiveReach}\left(r, x, y\right) \land \operatorname{PositiveReach}\left(r, y, x\right)\}$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.communicatingClass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Communicating class of a configuration

**Definition 1.14 (Closed communicating classes).**

$$\operatorname{ClosedClass}\left(r, C\right) \iff (\exists x \in \operatorname{Config}\left(n\right), C = \operatorname{communicatingClass}\left(r, x\right)) \land (\forall x: C, \forall y: \operatorname{Config}\left(n\right), 0<\operatorname{transition}\left(r, x, y\right) \longrightarrow y \in C)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.ClosedClass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

Closed communicating classes

**Theorem 1.15 (Exact support and recurrence for every ring length).**

$$\begin{aligned}\forall n: \mathbb{N}, \forall r: \mathbb{R}, ((3 \leq n + 1) \land (0<r<1)) \longrightarrow\\(\forall x: \operatorname{Config}\left(n\right), \forall y: \operatorname{Config}\left(n\right), 0<\operatorname{transition}\left(r, x, y\right) \iff \operatorname{Edge}\left(x, y\right)) \land\\(\forall x: \operatorname{Config}\left(n\right), \forall y: \operatorname{Config}\left(n\right), 0 \leq \operatorname{transition}\left(r, x, y\right)) \land\\(\forall x: \operatorname{Config}\left(n\right), \sum_{y \in \operatorname{Config}\left(n\right)}\operatorname{transition}\left(r, x, y\right) = 1) \land\\(\forall b: \operatorname{Bool}, \forall x: \operatorname{Config}\left(n\right), 0<\operatorname{transition}\left(r, \operatorname{consensus}\left(n, b\right), x\right)) \land\\(\forall x: \operatorname{Config}\left(n\right), \forall b: \operatorname{Bool}, \operatorname{PositiveReach}\left(r, x, \operatorname{consensus}\left(n, b\right)\right) \iff \neg \operatorname{Frozen}\left(x\right)) \land\\(\forall x: \operatorname{Config}\left(n\right), \operatorname{Absorbing}\left(r, x\right) \iff (4 \mid n + 1) \land ((\exists! s: \operatorname{Fin}\left(4\right), x = \operatorname{rotation}\left(n, s\right)))) \land\\(4 \mid n + 1 \longrightarrow \forall C: \operatorname{Set}\left(\operatorname{Config}\left(n\right)\right), \operatorname{ClosedClass}\left(r, C\right) \iff \exists! s: \operatorname{Fin}\left(4\right), C = \{\operatorname{rotation}\left(n, s\right)\}) \land\\(\neg (4 \mid n + 1) \longrightarrow ((\forall x: \operatorname{Config}\left(n\right), \forall y: \operatorname{Config}\left(n\right), \operatorname{PositiveReach}\left(r, x, y\right)) \land (\forall C: \operatorname{Set}\left(\operatorname{Config}\left(n\right)\right), \operatorname{ClosedClass}\left(r, C\right) \iff C = \operatorname{univ})))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.all_ring_classification` (`✓ std3`). ∎

*Resolves.* `Problems/munoz-nuno-2026-p1-recurrence` (proved) by `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.all_ring_classification`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"munoz-nuno-2026-p1-recurrence","declaration_gid":"D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.all_ring_classification","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Francisco J. Muñoz, Juan Carlos Nuño (2026). *Exact structure and metastability in a probabilistic cellular automaton between Wolfram rules 23, 77, 178 and 232*. DOI: [10.48550/arXiv.2611.39857](https://doi.org/10.48550/arXiv.2611.39857). URL: <https://arxiv.org/abs/2611.39857v1>.

*Commentary.*

The product is positive exactly when all tie sites retain their old bits. Either consensus can reach every configuration in one step.

Xor each wall bit with the parity of its site. Interior flips transpose unequal adjacent staggered bits, enabling every arrangement of a fixed weight. In odd length a boundary flip changes weight by two. In even length an eligible adjacent pair can flip at once to change 010 into 111 or 101 into 000.

The wall sum fixes the parity of the target weight. The even-length extremes are frozen. Every other weight can be moved to the consensus weight and the staggered bits rearranged to the parity word.

When four divides the length, the frozen states are the four distinct phases of 0011. Every other state can reach them via consensus and has no return path from them. Otherwise every pair is connected through consensus.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Absorbing`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.ClosedClass`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Config`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Edge`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Frozen`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.PositiveReach`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.Site`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.all_ring_classification`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.communicatingClass`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.consensus`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.kernel`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.next`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.prev`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.rotation`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence.transition`
