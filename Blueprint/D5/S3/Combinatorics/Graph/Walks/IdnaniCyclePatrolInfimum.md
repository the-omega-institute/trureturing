# The expected cover-time infimum on a cycle

## Abstract

Independent Bernoulli steps on a cycle have a sharp expected first-cover-time infimum.

**Definition 1.1 (Directions of the walk).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.Path`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.Path` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kiyan Idnani (2026). *Last-Coverage Probabilities of Random Walks on Cycle Graphs for Symmetric, Biased, and Time-Dependent Walks*. DOI: [10.48550/arXiv.2610.15115](https://doi.org/10.48550/arXiv.2610.15115). URL: <https://arxiv.org/html/2610.15115v1#S6.I1.i5>.

*Commentary.*

A Path is a function from natural times to Bool. True gives a clockwise step of +1 and false a counterclockwise step of −1.

**Definition 1.2 (Clockwise step schedule).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.Schedule`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.Schedule` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kiyan Idnani (2026). *Last-Coverage Probabilities of Random Walks on Cycle Graphs for Symmetric, Biased, and Time-Dependent Walks*. DOI: [10.48550/arXiv.2610.15115](https://doi.org/10.48550/arXiv.2610.15115). URL: <https://arxiv.org/html/2610.15115v1#S6.I1.i5>.

*Commentary.*

A Schedule is a function from natural times to the closed real unit interval.

**Definition 1.3 (Independent directions with specified probabilities).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.law`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.law` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kiyan Idnani (2026). *Last-Coverage Probabilities of Random Walks on Cycle Graphs for Symmetric, Biased, and Time-Dependent Walks*. DOI: [10.48550/arXiv.2610.15115](https://doi.org/10.48550/arXiv.2610.15115). URL: <https://arxiv.org/html/2610.15115v1#S6.I1.i5>.

*Commentary.*

For every Schedule p, law(p) is the countable product of the Bernoulli measures on Bool with true probability p(t) at each time t.

**Definition 1.4 (First time all vertices are visited).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.coverTime`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.coverTime` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kiyan Idnani (2026). *Last-Coverage Probabilities of Random Walks on Cycle Graphs for Symmetric, Biased, and Time-Dependent Walks*. DOI: [10.48550/arXiv.2610.15115](https://doi.org/10.48550/arXiv.2610.15115). URL: <https://arxiv.org/html/2610.15115v1#S6.I1.i5>.

*Commentary.*

For a natural n and a Path, the walk starts at 0 in ZMod(n + 3). The cover time is the least natural time t at which every residue has occurred as a position at some time j ≤ t. It is represented by an extended nonnegative real and equals infinity when the walk never covers.

**Definition 1.5 (Expected first-cover time).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.expected`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.expected` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kiyan Idnani (2026). *Last-Coverage Probabilities of Random Walks on Cycle Graphs for Symmetric, Biased, and Time-Dependent Walks*. DOI: [10.48550/arXiv.2610.15115](https://doi.org/10.48550/arXiv.2610.15115). URL: <https://arxiv.org/html/2610.15115v1#S6.I1.i5>.

*Commentary.*

For a natural n and a Schedule p, expected(n,p) is the nonnegative Lebesgue integral of coverTime(n,·) against law(p).

**Definition 1.6 (Admissible schedules).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.Admissible`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.Admissible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kiyan Idnani (2026). *Last-Coverage Probabilities of Random Walks on Cycle Graphs for Symmetric, Biased, and Time-Dependent Walks*. DOI: [10.48550/arXiv.2610.15115](https://doi.org/10.48550/arXiv.2610.15115). URL: <https://arxiv.org/html/2610.15115v1#S6.I1.i5>.

*Commentary.*

A Schedule p is admissible when there exists a real c > 0 such that c ≤ p(t) ≤ 1 − c for every natural t. The margin c belongs to the schedule.

**Theorem 1.7 (Finite expectations and their unattained infimum).**

$$\forall n: \mathbb{N}, (\forall p: \operatorname{Schedule}, \operatorname{Admissible}\left(p\right) \Rightarrow (\operatorname{expected}\left(n, p\right)<\infty \land (n+2: \overline{\mathbb{R}}_{\ge0})<\operatorname{expected}\left(n, p\right))) \land \operatorname{IsGLB}\left(\left\{e: \overline{\mathbb{R}}_{\ge0} \mid \exists p: \operatorname{Schedule}, \operatorname{Admissible}\left(p\right) \land \operatorname{expected}\left(n, p\right)=e\right\}, (n+2: \overline{\mathbb{R}}_{\ge0})\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.result` (`✓ std3`). ∎

*Resolves.* `Problems/idnani-2026-cycle-patrol-speed` (proved) by `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"idnani-2026-cycle-patrol-speed","declaration_gid":"D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kiyan Idnani (2026). *Last-Coverage Probabilities of Random Walks on Cycle Graphs for Symmetric, Biased, and Time-Dependent Walks*. DOI: [10.48550/arXiv.2610.15115](https://doi.org/10.48550/arXiv.2610.15115). URL: <https://arxiv.org/html/2610.15115v1#S6.I1.i5>.

*Commentary.*

For each natural n, every admissible schedule on the cycle of n + 3 vertices has finite expectation strictly greater than n + 2. The greatest lower bound of the set of these expectations is n + 2.

A block of n + 2 clockwise steps covers from every starting vertex. Disjoint blocks give a geometric tail bound. A reversal in the first pair of steps has positive probability and repeats the start, so it forces at least one step beyond n + 2. Admissible constant schedules with clockwise probability tending to 1 make their geometric upper bounds tend to n + 2.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.Admissible`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.Path`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.Schedule`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.coverTime`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.expected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.law`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/IdnaniCyclePatrolInfimum.result`
