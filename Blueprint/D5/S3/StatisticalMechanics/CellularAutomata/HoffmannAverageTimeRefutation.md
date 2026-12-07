# Unequal mean classification times for F and HA

## Abstract

On a seven-cell binary ring, the uniform mean first-hitting times of F and HA are 146363/5120 and 9163/320 microsteps, respectively. HA exceeds F by 49/1024 microsteps. Homogeneity is absorbing, and the exact rational transition equations determine these means through the convergent survival series.

**Definition 1.1 (Asynchronous paired update).**

$$\forall n \in \mathbb{N},\; [\operatorname{NeZero}\left(n\right)] \forall a \in Bool,\; \forall x \in \operatorname{Fin}\left(n\right) \to Bool,\; \forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(n\right),\; \operatorname{step}\left(a, x, i\right)\left(j\right) = \operatorname{ite}\left(x\left(i - 1\right) \ne x\left(i\right) \lor \left(x\left(i + 1\right) \ne x\left(i + 2\right) \land \left(a = false \lor x\left(i\right) = x\left(i + 1\right)\right)\right), \operatorname{ite}\left(j = i \lor j = i + 1, \operatorname{not}\left(x\left(j\right)\right), x\left(j\right)\right), x\left(j\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.step` (`✓ std3`).

*Citation.* Rolf Hoffmann (2026). *Towards New Parity Rules with Asynchronous Updating Inspired by Fatès’s Rule*. URL: <https://arxiv.org/abs/2610.14026v1>.

*Commentary.*

The configuration is a Boolean function on Fin n with modular indices. Each microstep independently selects a uniform site i. Write L, Z, R and Q for the bits at i-1, i, i+1 and i+2. Rule F activates when L differs from Z or R differs from Q. Rule HA activates when L differs from Z or when Z equals R and R differs from Q. An active selection simultaneously complements the two middle bits. An inactive selection leaves the configuration intact and still consumes a microstep. The flag a is false for F in Section 2 and true for HA in Section 3.4.

**Definition 1.2 (First-hit survival probabilities).**

$$\forall n \in \mathbb{N},\; [\operatorname{NeZero}\left(n\right)] \forall a \in Bool,\; \forall x \in \operatorname{Fin}\left(n\right) \to Bool,\; \operatorname{survival}\left(a, 0, x\right) = \operatorname{ite}\left(\forall i \in \operatorname{Fin}\left(n\right),\; x\left(i\right) = x\left(0\right), 0, 1\right) \land \left(\forall t \in \mathbb{N},\; \operatorname{survival}\left(a, t + 1, x\right) = \frac{\sum_{i:\operatorname{Fin}\left(n\right)} \operatorname{survival}\left(a, t, \operatorname{step}\left(a, x, i\right)\right)}{n}\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.survival` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The time-zero value is the indicator of nonhomogeneity. Each successor value is the average of the preceding values over all n site choices. Both homogeneous states are fixed by both rules, so the probability of being nonhomogeneous at time t equals the probability that the first hitting time exceeds t.

**Definition 1.3 (Uniform mean classification time).**

$$\forall n \in \mathbb{N},\; [\operatorname{NeZero}\left(n\right)] \forall a \in Bool,\; \operatorname{classificationTime}\left(n, a\right) = \operatorname{tsum}\left((t:\mathbb{N} \mapsto \operatorname{ofReal}\left(\frac{\sum_{x:\operatorname{Fin}\left(n\right) \to Bool} \operatorname{realCast}\left(\operatorname{survival}\left(a, t, x\right)\right)}{2^{n}}\right))\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.classificationTime` (`✓ std3`).

*Citation.* Rolf Hoffmann (2026). *Towards New Parity Rules with Asynchronous Updating Inspired by Fatès’s Rule*. URL: <https://arxiv.org/abs/2610.14026v1>.

*Commentary.*

The extended nonnegative sum of survival probabilities averaged over the 2^n labelled configurations is the expected first hitting time. The t=0 term counts all initially nonhomogeneous configurations, while the two initially homogeneous configurations contribute zero throughout. This is the microstep convention of Section 4.

**Definition 1.4 (Exact equality for all positive odd sizes).**

$$claim \Leftrightarrow \left(\forall n \in \mathbb{N},\; [\operatorname{NeZero}\left(n\right)] \operatorname{Odd}\left(n\right) \Rightarrow \operatorname{classificationTime}\left(n, false\right) = \operatorname{classificationTime}\left(n, true\right)\right)$$

*Formalization.* `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.claim` (`✓ std3`).

*Citation.* Rolf Hoffmann (2026). *Towards New Parity Rules with Asynchronous Updating Inspired by Fatès’s Rule*. URL: <https://arxiv.org/abs/2610.14026v1>.

*Commentary.*

Section 4.1 asks whether the average classification times of F and HA are exactly equal. The assertion quantifies over every nonzero odd natural number n.

**Theorem 1.5 (Seven-cell refutation).**

$$\neg \left(\forall n \in \mathbb{N},\; [\operatorname{NeZero}\left(n\right)] \operatorname{Odd}\left(n\right) \Rightarrow \operatorname{classificationTime}\left(n, false\right) = \operatorname{classificationTime}\left(n, true\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/hoffmann-2026-f-ha-average-time` (refuted) by `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hoffmann-2026-f-ha-average-time","declaration_gid":"D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rolf Hoffmann (2026). *Towards New Parity Rules with Asynchronous Updating Inspired by Fatès’s Rule*. URL: <https://arxiv.org/abs/2610.14026v1>.

*Commentary.*

For each rule, a rational value function h satisfies the first-step equation on every labelled state using all seven native site transitions. The equation adds the nonhomogeneity indicator to the mean of h after one selection. Both homogeneous states have value zero, and every other value is between 0 and 32. Rotation of odd-parity words and complementation of even-parity words are used for the value lookup. The three-step chance of absorption is at least 1/343 from any state. Thus survival at time 3k is at most (342/343)^k. Telescoping the first-step equation gives the survival sum because its remainder is bounded at 3k by 32 times this geometric factor and tends to zero. Averaging the resulting first-hitting-time expectations with weight 1/128 for each labelled state includes both homogeneous starts with time zero. The exact mean is 146363/5120 microsteps for F and 9163/320 for HA. Subtraction gives 49/1024 microsteps for HA minus F, refuting the universal equality at n=7.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.claim`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.classificationTime`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.result`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.step`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.survival`
