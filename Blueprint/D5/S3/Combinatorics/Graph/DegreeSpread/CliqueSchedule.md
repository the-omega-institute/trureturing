# Cyclic durations and clique schedules

## Abstract

Cyclic duration orderings and their sequential clique graphs.

The CaroZarbProbe schedule has d seed vertices and L arrival positions on the disjoint sum of the two vertex types. Each arrival i in Fin L has a natural duration u(i) and endpoint i + u(i). Its residue assigns a retirement step, and a positive quotient records an endpoint at or beyond L.

**Definition 1.1 (Endpoint residue).**

$$\operatorname{endpointRemainder}\left(u, i\right) = \left(i + \operatorname{u}\left(i\right)\right) \bmod L$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.endpointRemainder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

For positive L, the remainder is a position in Fin L. Positions are identified with their natural values in the formulas.

**Definition 1.2 (Number of cycles crossed).**

$$\operatorname{endpointQuotient}\left(u, i\right) = \left\lfloor\frac{i + \operatorname{u}\left(i\right)}{L}\right\rfloor$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.endpointQuotient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

Here division means the natural quotient. The display uses the positive cycle length of the schedule.

**Theorem 1.3 (Cyclic ordering with a prescribed final label).**

$$\left(0 < L \land \sum_{i\in\operatorname{Fin}\left(L\right)} \operatorname{u}\left(i\right) = d \cdot L\right) \Rightarrow \left(\exists o \in \operatorname{Perm}\left(\operatorname{Fin}\left(L\right)\right),\; \operatorname{o}\left(L - 1\right) = b \land \left(\operatorname{Bijective}\left(\operatorname{endpointRemainder}\left(u\circ o\right)\right) \land \left(\sum_{i\in\operatorname{Fin}\left(L\right)} \operatorname{endpointQuotient}\left(u\circ o, i\right) = d \land \left|\operatorname{Wrapped}\left(u\circ o\right)\right| \le d\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.exists_label_order_with_wrapper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

Apply Hall's prescribed-difference theorem to the durations modulo L. Translate the position numbering to place the distinguished label b in Fin L last. Summing the division identities cancels the sums of positions and permuted endpoint residues, leaving quotient sum d. The set in the last bound consists of positions with positive quotient. `D5/S3/FiniteGroups/Hall/PrescribedDifferences.numbering_iff_sum_eq_zero`

**Lemma 1.4 (Wrapped positions other than the last).**

$$\left(0 < L \land \left(0 < \operatorname{u}\left(L - 1\right) \land \left|\operatorname{Wrapped}\left(u\right)\right| \le d\right)\right) \Rightarrow \left|\operatorname{Wrapped}\left(u\right) \setminus \left\{L - 1\right\}\right| \le d - 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.card_other_wrapped_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

The positive last duration places the final position among the wrapped arrivals.

**Theorem 1.5 (Realization by a clique schedule).**

$$\left(0 < L \land \left(\operatorname{Bijective}\left(\operatorname{endpointRemainder}\left(u\right)\right) \land \left|\operatorname{Wrapped}\left(u\right)\right| \le d\right)\right) \Rightarrow \left(\exists r \in \operatorname{Fin}\left(L\right) \to \operatorname{Sum}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(L\right)\right),\; \operatorname{Injective}\left(r\right) \land \left(\left(\forall s \in \operatorname{Fin}\left(L\right),\; \forall i \in \operatorname{Fin}\left(L\right),\; \operatorname{r}\left(s\right) = \operatorname{inr}\left(i\right) \Leftrightarrow s = i + \operatorname{u}\left(i\right)\right) \land \left(\left(\forall t \in \mathbb{N},\; \left|\operatorname{activeBefore}\left(r, t\right)\right| = d \land \operatorname{IsClique}\left(\operatorname{scheduleGraph}\left(r\right), \operatorname{activeBefore}\left(r, t\right)\right)\right) \land \left(\left(\forall i \in \operatorname{Fin}\left(L\right),\; \operatorname{earlierNeighbors}\left(\operatorname{scheduleGraph}\left(r\right), \mathit{schedulePosition}, \operatorname{inr}\left(i\right)\right) = \operatorname{activeBefore}\left(r, i\right)\right) \land \left(\forall i \in \operatorname{Fin}\left(L\right),\; \operatorname{deg}\left(\operatorname{scheduleGraph}\left(r\right), \operatorname{inr}\left(i\right)\right) = d + \operatorname{min}\left(\operatorname{u}\left(i\right), L - 1 - i\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.exists_schedule_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

Each step attaches its arrival to all currently active vertices, then retires the scheduled vertex. A seed retires at a wrapped residue in place of the corresponding arrival. The active set retains d vertices and is a clique at every cut. An arrival can meet later arrivals through its own retirement step. The last step truncates that count, and a zero duration gives no later neighbors.

**Lemma 1.6 (Degree of the last arrival).**

$$\left(0 < L \land \left|\operatorname{activeBefore}\left(r, L - 1\right)\right| = d\right) \Rightarrow \operatorname{deg}\left(\operatorname{scheduleGraph}\left(r\right), \operatorname{inr}\left(L - 1\right)\right) = d$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.scheduleGraph_degree_last` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

For a retirement map r on a nonempty schedule, the last arrival has exactly the vertices active just before its step as neighbors.

**Lemma 1.7 (Degree of an unwrapped arrival).**

$$\left(\forall s \in \operatorname{Fin}\left(L\right),\; \forall i \in \operatorname{Fin}\left(L\right),\; \operatorname{r}\left(s\right) = \operatorname{inr}\left(i\right) \Leftrightarrow s = i + \operatorname{u}\left(i\right)\right) \Rightarrow \left(\forall i \in \operatorname{Fin}\left(L\right),\; \left(\left|\operatorname{activeBefore}\left(r, i\right)\right| = d \land \operatorname{endpointQuotient}\left(u, i\right) = 0\right) \Rightarrow \operatorname{deg}\left(\operatorname{scheduleGraph}\left(r\right), \operatorname{inr}\left(i\right)\right) = d + \operatorname{u}\left(i\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.scheduleGraph_degree_unwrapped` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Christina Zarb (2026). *Spreads of degrees in maximal d-degenerate graphs*. DOI: [10.48550/arXiv.2612.16300](https://doi.org/10.48550/arXiv.2612.16300). URL: <https://arxiv.org/abs/2612.16300v1>.

*Commentary.*

An arrival i in Fin L supplies positivity of L. A zero quotient puts its endpoint in the schedule, so the arrival realizes its full duration.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.card_other_wrapped_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.endpointQuotient`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.endpointRemainder`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.exists_label_order_with_wrapper_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.exists_schedule_graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.scheduleGraph_degree_last`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeSpread/CliqueSchedule.scheduleGraph_degree_unwrapped`
- Truth anchor: `D5/S3/FiniteGroups/Hall/PrescribedDifferences.numbering_iff_sum_eq_zero`
- Dependency: [D5/S3/Combinatorics/Graph/DeletionResilientCliques/ColorableInducedSubgraph](../DeletionResilientCliques/ColorableInducedSubgraph.md)
- Dependency: [D5/S3/FiniteGroups/Hall/PrescribedDifferences](../../../FiniteGroups/Hall/PrescribedDifferences.md)
