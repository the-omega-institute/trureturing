# The upper inequality in conjecture C2 fails

## Abstract

A six-clock extreme-value copula refutes the upper bound in conjecture C2.

**Definition 1.1 (The conjectured upper bound).**

$$claim\iff (\forall mu: \operatorname{Measure}\left(\mathbb{R}\times\mathbb{R}\right), \operatorname{IsMaxStableCopulaLaw}\left(mu\right)\implies \operatorname{spearmanRho}\left(mu\right)\leq \operatorname{c2Ceiling}\left(\operatorname{kendallTau}\left(mu\right)\right))$$

*Formalization.* `D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.claim` (`✓ std3`).

*Citation.* Manuela Schreyer; Roland Paulin; Wolfgang Trutschnig (2017). *On the exact region determined by Kendall’s tau and Spearman’s rho*. DOI: [10.48550/arXiv.1502.04620](https://doi.org/10.48550/arXiv.1502.04620). URL: <https://arxiv.org/abs/1502.04620v2>.

*Commentary.*

The assertion is universal over bivariate probability measures with uniform marginal pushforwards and positive-exponent max stability. The ceiling is the upper function in Section 6 of the cited paper.

**Theorem 1.2 (A six-clock counterexample).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.result` (`✓ std3`). ∎

*Resolves.* `Problems/schreyer-paulin-trutschnig-c2` (refuted) by `D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"schreyer-paulin-trutschnig-c2","declaration_gid":"D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Commentary.*

The single law gives Kendall tau 334/9065 and Spearman rho 2143595/38780379. The exact gap over three halves of tau is 2718796/351544135635. The conjectured ceiling is smaller still.

## References

- Truth anchor: `D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.claim`
- Truth anchor: `D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2.result`
- Dependency: [D5/S3/Analytic/Probability/ExtremeValueCopula/CopulaLaw](CopulaLaw.md)
