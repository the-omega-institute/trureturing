# The constant flux that shows every state

## Abstract

Under the constant flux with the bit 1 on every axis no axis of any state is ambiguous. For two or more axes a constant flux separates all states of the ring cell exactly when it is this flux, and every other constant flux has a hidden symmetry.

**Theorem 1.1 (No ambiguity under the flux 1).**

$$\forall d \in \mathbb{N}, [\operatorname{NeZero}(d)], \forall s \in \operatorname{State}(d), \operatorname{ambiguousAxes}_{1}(s) = \emptyset$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/FluxOne.ambiguousAxes_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The word 1 has the bit 1 on every axis. If the ring cell is driven with this constant flux, no axis of any state is ambiguous, for every ring with at least one axis. Ambiguous means that the next axis shows the sequence wave_a, the axis after it is 0 at the times congruent to a - 1 modulo three, and the code is 2 or the cyclic code of phase a.

Write x_j(t) for the public bit of the axis k + j at time t and T for the shift of time. The rule of the cell is x_j(t + 2) + x_j(t) = g_j(t + 1) + 1, where g_j is the reading of the axis k + j. The filter K = 1 + T^2 + T^4 satisfies K(1 + T^2) = 1 + T^6 over the field with two elements, and it maps every sequence wave_a to zero. Call a sequence good if it has a period 3 * 2^m with m >= 1 and no iterate of K makes it constant on a residue class of times modulo three.

If the axis k is ambiguous, then x_0 satisfies x_0(t + 2) + x_0(t) = wave_a(t + 1) + 1, which makes x_0 good. If x_(j+1) is good and x_(j+2) has a period 3 * 2^m, then x_j is good: when the code is 2, the reading of the axis is x_(j+1) itself; when the code is cyclic, the filter acts invertibly on the part of the reading that lives on one residue class, because T^6 - 1 is nilpotent on sequences of period 3 * 2^m. Going once around the ring from x_d = x_0 one arrives at x_2, which would be good. But the ambiguity of the axis k says that x_2 is zero on the class of a - 1.

**Theorem 1.2 (Observability under a constant flux).**

$$\begin{gathered}\forall d \in \mathbb{N}, 2 \le d \implies \forall E \in \operatorname{Bits}(d),\\{} (\operatorname{Injective}(\operatorname{controlledBehavior}((x \in \operatorname{Unit} \mapsto \operatorname{ringTick}_{E}), \operatorname{output})) \iff E = 1) \land\\{} ((\exists \alpha : \operatorname{State}(d) \to \operatorname{State}(d), \alpha \neq \operatorname{id} \land (\forall s \in \operatorname{State}(d), \operatorname{output}(\alpha(s)) = \operatorname{output}(s)) \land\\{} (\forall s \in \operatorname{State}(d), \alpha(\operatorname{ringTick}_{E}(s)) = \operatorname{ringTick}_{E}(\alpha(s)))) \iff E \neq 1)\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/FeistelCells/FluxOne.constantFlux_observable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edward F. Moore (1956). *Gedanken-Experiments on Sequential Machines*. DOI: [10.1515/9781400882618-006](https://doi.org/10.1515/9781400882618-006). URL: <https://doi.org/10.1515/9781400882618-006>.

*Commentary.*

Let the ring have at least two axes and let the same flux E be played at every tick. The public record determines the whole state, including the private word, exactly if E has the bit 1 on every axis. For every other constant flux there is a map of the states, different from the identity, that keeps the public words and commutes with the tick; the record cannot distinguish a state from its image.

For E = 1 the previous theorem applies, because equal records mean an exchange of codes on ambiguous axes. If E(k) = 0 for some axis k, a hidden code is written down explicitly. Let the axis k + 1 follow wave_0 and let all other axes follow 1 + wave_0. On an axis j other than k use the code 2 if E(j) = 1 and the cyclic code of phase 0 if E(j) = 0. On the axis k both the code 2 and the cyclic code of phase 0 fit. This is an orbit of period three, and the two choices on the axis k give two states with the same record.

The bound d >= 2 is needed for the second direction: for d = 1 the axes k and k + 1 are the same.

## References

- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/FluxOne.ambiguousAxes_one`
- Truth anchor: `D5/S3/ObserverMemory/FeistelCells/FluxOne.constantFlux_observable_iff`
- Dependency: [D5/S3/ObserverMemory/FeistelCells/ConstantFlux](ConstantFlux.md)
