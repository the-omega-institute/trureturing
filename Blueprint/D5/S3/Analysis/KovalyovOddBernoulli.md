# Odd-degree Bernoulli bounds in ordered exponential fields

## Abstract

A single odd Taylor lower bound implies the corresponding generalized Bernoulli inequality.

**Theorem 1.1 (The odd-degree bound and its equality case).**

$$\forall F \in \operatorname{Type},\; [\operatorname{Field}\left(F\right)] [\operatorname{LinearOrder}\left(F\right)] [\operatorname{IsStrictOrderedRing}\left(F\right)] \forall e \in \operatorname{FieldExponential}\left(F\right),\; \forall n \in \mathbb{N},\; \operatorname{Odd}\left(n\right) \Rightarrow \left((\forall u \in F,\; \operatorname{truncExp}\left(n, u\right) \le e.\operatorname{exp}\left(u\right)) \Rightarrow \left(\forall x \in F,\; \forall y \in F,\; -1 < x \Rightarrow \left((n: F) < y \Rightarrow \left(\operatorname{truncBinom}\left(n, y, x\right) \le e.\operatorname{exp}\left(y \cdot e.\operatorname{log}\left(1 + x\right)\right) \land (\operatorname{truncBinom}\left(n, y, x\right) = e.\operatorname{exp}\left(y \cdot e.\operatorname{log}\left(1 + x\right)\right) \Leftrightarrow x = 0)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/KovalyovOddBernoulli.question_5_4` (`✓ std3`). ∎

*Resolves.* `Problems/kovalyov-2026-question-5-4-odd-bernoulli` (proved) by `D5/S3/Analysis/KovalyovOddBernoulli.question_5_4`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kovalyov-2026-question-5-4-odd-bernoulli","declaration_gid":"D5/S3/Analysis/KovalyovOddBernoulli.question_5_4","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Konstantin Kovalyov (2026). *On a fragment of the universal theory of the real exponential field and x^y-integer parts of its models*. DOI: [10.48550/arXiv.2612.01938](https://doi.org/10.48550/arXiv.2612.01938). URL: <https://arxiv.org/html/2612.01938v1#S5.Thmtheorem4>.

*Commentary.*

Let F be a field with a compatible linear order and let e satisfy the four exponential field axioms. The universal Taylor lower bound is taken at the single odd degree n. The inequalities on x and y make 1+x positive and y minus the image of n positive. The power in the question is the exponential of y times the logarithm of 1+x. Put z = log(1+x) and w = y−n. Dividing the binomial sum by the positive factor (1+x) to the n-th power gives a rising-factorial sum. Subtract it from the Taylor polynomial E_n(wz) to obtain the gap

$\left(E_{n}\right)\left(w \cdot z\right) - \sum_{k=0}^{n} \frac{(w)^{\overline{k}}}{k!} \cdot (1 - e.\operatorname{exp}\left(-z\right))^{k}$

Over the reals, gapCoeff_deriv extracts the coefficient recurrence from the derivative identity in the proof of Kovalyov's Lemma 3.24, with y = n+1+w at degree n+1. For odd n and x different from zero, the repository proof strengthens Kovalyov's real comparison by proving strict positivity for the coefficients of w in degrees 1 through n. For a finite logarithm with nonzero standard part, standard-part transfer gives strictness in the ordered exponential field. Infinite logarithms are handled by coefficient estimates. The negative infinite branch uses the degree-n Taylor lower bound together with the exponential law.

For each j from 1 through n, the formal coefficient of w to the j-th power in the gap has zero z-coefficients through degree n. Its degree-n+1 coefficient is $\frac{[w^{j}](w)^{\overline{n + 1}}}{(n + 1)!}$. Here the overline denotes the rising factorial. At a nonzero infinitesimal z, the degree-n lower bound controls the error in replacing the actual exponential with its formal truncation. The actual gap coefficient divided by z to the even power n+1 has that positive standard part.

At x=0 both sides are one. For each fixed odd n the inequality gives the paper's conclusion in every model of its finite fragment, which contains the degree-n axiom. First-order completeness gives the provability assertion of Question 5.4. The equality characterization is a strengthening of the paper's inequality.

## References

- Truth anchor: `D5/S3/Analysis/KovalyovOddBernoulli.question_5_4`
- Dependency: [D5/S3/Analysis/KovalyovOddBernoulli/Estimates](KovalyovOddBernoulli/Estimates.md)
