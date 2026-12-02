# Exponential races

## Abstract

Positive exponential races give joint tails and exact signed concordance.

**Theorem 1.1 (Joint exponential-clock tails).**

$$\forall n: \mathbb{N}, \forall a: \operatorname{Fin}\left(n\right)\to \mathbb{R}, \forall b: \operatorname{Fin}\left(n\right)\to \mathbb{R}, \forall x: \mathbb{R}, \forall y: \mathbb{R}, (\forall i: \operatorname{Fin}\left(n\right), 0\leq \operatorname{max}\left(\operatorname{a}\left(i\right)x, \operatorname{b}\left(i\right)y\right))\implies \operatorname{clockLaw}\left(n, \{e\mid \forall i: \operatorname{Fin}\left(n\right), \operatorname{a}\left(i\right)x\leq \operatorname{e}\left(i\right)\land \operatorname{b}\left(i\right)y\leq \operatorname{e}\left(i\right)\}\right)=\operatorname{ofReal}\left(\operatorname{exp}\left(-\sum_{i\in \operatorname{Fin}\left(n\right)} \operatorname{max}\left(\operatorname{a}\left(i\right)x, \operatorname{b}\left(i\right)y\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace.clockLaw_joint_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Independence turns the simultaneous threshold event into a product of exponential tails.

**Theorem 1.2 (Kendall concordance from common winners).**

$$\forall n: \mathbb{N}, \forall a: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, \forall b: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, (\forall i: \operatorname{Fin}\left(n+1\right), 0<\operatorname{a}\left(i\right)\land 0<\operatorname{b}\left(i\right))\implies \operatorname{kendallClock}\left(a, b\right)=\sum_{i\in \operatorname{Fin}\left(n+1\right)} \operatorname{toReal}\left(\operatorname{clockLaw}\left(n+1, \operatorname{commonWinner}\left(a, b, i\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace.kendallClock_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pooling two clocks per index produces independent fair copy labels. The labels at the two minimizing indices agree automatically for a common winner and with probability one half otherwise.

**Theorem 1.3 (Probability of a common winning clock).**

$$\forall n: \mathbb{N}, \forall a: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, \forall b: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, (\forall i: \operatorname{Fin}\left(n+1\right), 0<\operatorname{a}\left(i\right)\land 0<\operatorname{b}\left(i\right))\implies \forall i: \operatorname{Fin}\left(n+1\right), \operatorname{clockLaw}\left(n+1, \operatorname{commonWinner}\left(a, b, i\right)\right)=\operatorname{ofReal}\left(\frac{1}{1+\sum_{j\in \operatorname{Fin}\left(n\right)} \operatorname{max}\left(\frac{\operatorname{a}\left(\operatorname{succAbove}\left(i, j\right)\right)}{\operatorname{a}\left(i\right)}, \frac{\operatorname{b}\left(\operatorname{succAbove}\left(i, j\right)\right)}{\operatorname{b}\left(i\right)}\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace.commonWinner_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Condition on the candidate clock and integrate the simultaneous thresholds for the other clocks.

## References

- Truth anchor: `D5/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace.clockLaw_joint_tail`
- Truth anchor: `D5/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace.commonWinner_formula`
- Truth anchor: `D5/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace.kendallClock_eq_sum`
