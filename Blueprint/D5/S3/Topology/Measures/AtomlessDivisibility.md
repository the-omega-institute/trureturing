# Divisibility of finite atomless measurable sets

## Abstract

Exact measurable subdivision of a finite set with local atomlessness.

Let X be an arbitrary type in universe u, equipped with an arbitrary measurable space, and let mu be any measure on X. ENNReal denotes the extended nonnegative real numbers, including infinity. For a measurable set s of finite measure, assume that each positive measurable subset U of s contains a measurable subset v with 0 < mu(v) < mu(U). This is atomlessness on the finite carrier s; vanishing measure of singleton sets alone does not suffice.

**Theorem 1.1 (Every prescribed mass is attained).**

$$\begin{aligned}\forall X: Type_{u}, [\operatorname{MeasurableSpace}\left(X\right)]\\\forall mu: \operatorname{Measure}\left(X\right), \forall s: \operatorname{Set}\left(X\right), \\\operatorname{MeasurableSet}\left(s\right) \Rightarrow \operatorname{mu}\left(s\right) < \infty \Rightarrow\\(\forall U: \operatorname{Set}\left(X\right), \operatorname{MeasurableSet}\left(U\right) \Rightarrow U \subseteq s \Rightarrow 0 < \operatorname{mu}\left(U\right) \Rightarrow\\\exists v: \operatorname{Set}\left(X\right), \operatorname{MeasurableSet}\left(v\right) \land v \subseteq U \land 0 < \operatorname{mu}\left(v\right) \land \operatorname{mu}\left(v\right) < \operatorname{mu}\left(U\right)) \Rightarrow\\\forall a: ENNReal, a \leq \operatorname{mu}\left(s\right) \Rightarrow\\\exists t: \operatorname{Set}\left(X\right), \operatorname{MeasurableSet}\left(t\right) \land t \subseteq s \land \operatorname{mu}\left(t\right) = a\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AtomlessDivisibility.exists_measurable_subset_measure_eq` (`✓ std3`). ∎

*Citation.* D. H. Fremlin (2016). *Measure Theory, Volume 2: Broad Foundations, 2016 printing*. URL: <https://www1.essex.ac.uk/maths/people/fremlin/chap21.pdf>.

*Commentary.*

For every a in ENNReal with a <= mu(s), there is an actual measurable subset t of s whose measure equals a. Finiteness of mu(s) makes every admissible a finite. The conclusion includes a = 0 and a = mu(s), and allows s and X to be empty. No ambient finiteness, semifiniteness, sigma-finiteness, completeness, topology, or nonempty-carrier hypothesis is required.

Fremlin's Measure Theory, volume 2, 215D proves the finite-set divisibility theorem by the exhaustion principle 215A(c). Its splitting argument stays inside the original finite set, which gives the local hypothesis stated here. This is a formalization of that known theorem.

First consider the infimum of the positive masses of measurable subsets of a positive set U. If that infimum were positive, a set of mass less than twice the infimum could be split into two positive measurable parts. Each part would have at least the infimum mass, a contradiction. Thus U contains positive pieces below every positive mass bound.

Starting from the empty set, enlarge a measurable subset while keeping its mass at most a. At each step choose a disjoint addition with mass at least half the supremum of all admissible additions. The increasing union t is measurable and has mass at most a by continuity from below. If its mass were smaller, a positive piece w in s minus t would fit within the remaining budget. It would be admissible at every stage, forcing each stage's addition to have mass at least mu(w)/2. Taking the supremum of stage masses gives mu(t) + mu(w)/2 <= mu(t), contradicting finite mass and positivity.

## References

- Truth anchor: `D5/S3/Topology/Measures/AtomlessDivisibility.exists_measurable_subset_measure_eq`
