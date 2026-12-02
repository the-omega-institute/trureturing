# The copula law of an exponential race

## Abstract

Exponentiated exponential races give max-stable copula laws and their Kendall readout.

**Theorem 1.1 (CDF on the positive square).**

$$\forall n: \mathbb{N}, \forall a: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, \forall b: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, (\forall i: \operatorname{Fin}\left(n+1\right), 0<\operatorname{a}\left(i\right)\land 0<\operatorname{b}\left(i\right))\implies \forall u: \mathbb{R}, \forall v: \mathbb{R}, (u\in \operatorname{Ioc}\left(0, 1\right)\land v\in \operatorname{Ioc}\left(0, 1\right))\implies \operatorname{copulaCDF}\left(a, b, u, v\right)=\operatorname{exp}\left(-\sum_{i\in \operatorname{Fin}\left(n+1\right)} \operatorname{max}\left(\operatorname{a}\left(i\right)(-\operatorname{log}\left(u\right)), \operatorname{b}\left(i\right)(-\operatorname{log}\left(v\right))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw.cdf_log_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pushforward law sends each scaled minimum to the exponential of its negation.

**Theorem 1.2 (Max stability on the closed square).**

$$\forall n: \mathbb{N}, \forall a: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, \forall b: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, (\forall i: \operatorname{Fin}\left(n+1\right), 0<\operatorname{a}\left(i\right)\land 0<\operatorname{b}\left(i\right))\implies \forall u: \mathbb{R}, \forall v: \mathbb{R}, \forall r: \mathbb{R}, (u\in \operatorname{Icc}\left(0, 1\right)\land v\in \operatorname{Icc}\left(0, 1\right)\land 0<r)\implies \operatorname{copulaCDF}\left(a, b, u^{r}, v^{r}\right)=(\operatorname{copulaCDF}\left(a, b, u, v\right))^{r}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw.max_stable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exponent in the CDF scales linearly under the power transformation. The zero-coordinate faces are covered by the vanishing CDF.

**Theorem 1.3 (Kendall concordance for the pushforward law).**

$$\forall n: \mathbb{N}, \forall a: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, \forall b: \operatorname{Fin}\left(n+1\right)\to \mathbb{R}, (\forall i: \operatorname{Fin}\left(n+1\right), 0<\operatorname{a}\left(i\right)\land 0<\operatorname{b}\left(i\right))\implies \operatorname{kendallTau}\left(\operatorname{copulaLaw}\left(a, b\right)\right)=\operatorname{kendallClock}\left(a, b\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw.kendallTau_eq_clock` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Strict concordance is transported along the coordinate map. Ties between independent draws have probability zero.

## References

- Truth anchor: `D5/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw.cdf_log_formula`
- Truth anchor: `D5/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw.kendallTau_eq_clock`
- Truth anchor: `D5/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw.max_stable`
- Dependency: [D5/S3/Analytic/Probability/ExtremeValueCopula/ExponentialRace](ExponentialRace.md)
