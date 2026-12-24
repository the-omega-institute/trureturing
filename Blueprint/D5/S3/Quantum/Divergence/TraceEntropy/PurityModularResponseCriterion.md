# When purity loss determines modular energy to first order

## Abstract

First-order purity loss determines first-order modular energy exactly when the nonzero reference populations take at most two values.

**Definition 1.1 (Populations of an amplitude vector).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.population`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.population` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real amplitude vector a on a finite index set, the population of level i is the squared amplitude at i divided by the sum of all squared amplitudes. These are the diagonal entries of the fully pinched normalized density.

**Definition 1.2 (Purity deficit).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.deficit`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.deficit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One minus the sum of the squared populations, that is, one minus the trace of the square of the diagonal density.

**Definition 1.3 (Expectation of fixed level energies).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.modularMean`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.modularMean` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The populations of a weighted by a fixed real energy K at each level.

**Definition 1.4 (First variation of the purity deficit).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.purityResponse`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.purityResponse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The derivative at t = 0 of the purity deficit along the straight amplitude path m + t v.

**Definition 1.5 (First variation of the modular energy).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.modularResponse`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.modularResponse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The derivative at t = 0 of the expectation of the fixed energies K along the straight amplitude path m + t v. The energies do not vary with t.

**Definition 1.6 (Values of the occupied populations).**

Lean statement: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.occupiedValues`

*Formalization.* `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.occupiedValues` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set of population values of the seed m at the levels where its amplitude is nonzero.

**Theorem 1.7 (At most two occupied populations).**

$$\begin{aligned}m \neq 0 \land (\forall i, m_{i} \neq 0 \Rightarrow K_{i}=-\operatorname{log}\left(p_{i}\right)) \Rightarrow\\((\exists c, \forall v, \Delta M\left(v\right)=c \Delta G\left(v\right)) \Leftrightarrow \operatorname{card}\left(S\right) \le 2) \land\\((\forall v, \Delta G\left(v\right)=0 \Rightarrow \Delta M\left(v\right)=0) \Leftrightarrow \operatorname{card}\left(S\right) \le 2) \land\\(\forall x, y, x \neq y \land S=\{x, y\} \Rightarrow 0 < \frac{\operatorname{log}\left(x\right)-\operatorname{log}\left(y\right)}{2(x-y)} \land \forall c, ((\forall v, \Delta M\left(v\right)=c \Delta G\left(v\right)) \Leftrightarrow c=\frac{\operatorname{log}\left(x\right)-\operatorname{log}\left(y\right)}{2(x-y)})) \land\\((\forall v, \Delta G\left(v\right)=0) \Leftrightarrow \operatorname{card}\left(S\right) \le 1) \land\\((\forall v, \Delta M\left(v\right)=0) \Leftrightarrow \operatorname{card}\left(S\right) \le 1)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.purity_modular_response_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the index set be finite and let m be a nonzero real amplitude vector, with populations p and with S the set of values of p at the levels where m is nonzero. The energy K at such a level is minus the logarithm of its population. At a level where m vanishes, K is an arbitrary real number. In the formula, Delta G is the purity response and Delta M the modular response, both functions of the direction v, which ranges over all real vectors.

Write q for the derivative of the populations at t = 0. It sums to zero and vanishes at the empty levels. Conversely, every such q arises from some direction v. The purity response is minus twice the sum of q times p, and the modular response is the sum of q times K, so the choice of K at the empty levels does not matter.

Suppose three levels carry distinct populations x, y and z. The rate q with entries z - y, x - z and y - x at these levels sums to zero and leaves the purity stationary to first order. Its modular response is the negative of the sum (z - y) log x + (x - z) log y + (y - x) log z. This sum is nonzero, since strict concavity of the logarithm prevents three points of its graph from being collinear. Thus the second condition fails, and the first fails with it.

If only two values x and y occur, then K is an affine function of p on the occupied levels, and the zero sum of q removes its constant term. This gives the stated constant, which is positive because the logarithm increases. Moving weight from a level with population x to one with population y changes the purity at first order, so no other constant works.

The same transfer of weight changes the modular energy at first order, because the logarithm is injective. Hence the purity response vanishes in every direction exactly when one value occurs, and so does the modular response. In that case every constant works.

The bound two cannot be raised: every seed with three or more occupied values violates both conditions. The hypothesis that m is nonzero excludes the seed that defines no density. The concavity mechanism is known, and the criterion is an elementary first-order form of it. Berry and Sanders, in Bounds on general entropy measures (arXiv:quant-ph/0305059, Lemma 4), show that stationary points of the Shannon entropy at fixed sum of squares have at most two distinct nonzero probabilities. Dall'Arno and Buscemi, in Tradeoff relations between accessible information, informational power, and purity (arXiv:1801.05185, Lemma 2), show that extrema of the von Neumann entropy at fixed purity have at most two distinct nonzero eigenvalues.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.deficit`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.modularMean`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.modularResponse`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.occupiedValues`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.population`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.purityResponse`
- Truth anchor: `D5/S3/Quantum/Divergence/TraceEntropy/PurityModularResponseCriterion.purity_modular_response_criterion`
