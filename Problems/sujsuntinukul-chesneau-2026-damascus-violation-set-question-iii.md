---
slug: sujsuntinukul-chesneau-2026-damascus-violation-set-question-iii
bibkey: sujsuntinukulchesneau2026damascus
doi: 10.1007/s11139-026-01345-1
url: https://arxiv.org/abs/2601.00916v4
triage: theorem
motivation_gids:
  - D5/S3/Analytic/DamascusViolationSetNesting.result
---

# Nesting of the Damascus violation sets

## Problem

Chanatip Sujsuntinukul and Christophe Chesneau ask the following in *Variants of the Damascus inequality*, arXiv:2601.00916v4, Section 5, page 19. [Pinned source, §5](https://arxiv.org/html/2601.00916v4#S5.p19)

> In addition to the above, it is natural to ask whether analogous structural properties hold for $\mathcal I_n^m$ when $m$ is arbitrary. Can one prove or disprove that $\mathcal I_n^m$ (i) stays uniformly away from $1$, (ii) is bounded, or (iii) forms an increasing family in $n$?

Write $f_n(t)=(t^n-1)/(t^{n+1}+1)$, $H_m=\{x\in(0,\infty)^m:\prod_{j=1}^m x_j=1\}$, and $\mathcal I_n^m=\{x\in H_m:\sum_{j=1}^m f_n(x_j)>0\}$. The positive assertion in Question (iii) is

$$\forall m,n\in\mathbb N,\quad 1\le m\;\Longrightarrow\;1\le n\;\Longrightarrow\;\mathcal I_n^m\subseteq\mathcal I_{n+1}^m.$$

For each fixed dimension, transitivity of the adjacent inclusions gives inclusion for all positive exponents $n\le n'$. Lean uses `Fin m → ℝ` for tuples and reuses `term`, `H`, and `I` from `D5.S3.Analytic.DamascusViolationSetBoundedness`, where `I n m` denotes $\mathcal I_n^m$.

## Motivation

The settling declaration is `D5.S3.Analytic.DamascusViolationSetNesting.result` in `D5/S3/Analytic/DamascusViolationSetNesting.lean`. Its statement `result : ¬ claim` negates the positive assertion above. The counterexample was preregistered in [issue #41380](https://github.com/the-omega-institute/trureturing/issues/41380).

## Gap

The four-coordinate witness addresses the arbitrary-dimension Question (iii). Conjecture 5.5 is the separate three-coordinate statement. [Pinned source, Conjecture 5.5](https://arxiv.org/html/2601.00916v4#S5.Thmtheorem5)

## Route

Take $x=(5/3,5/3,3/8,24/25)$. Each coordinate is positive, and $(5/3)^2(3/8)(24/25)=1$, so $x\in H_4$. The two exact sums are

$$
\begin{aligned}
\sum_{j=1}^{4} f_8(x_j) &= \frac{1585862654737336883983}{396530971711704874294201}>0,\\
\sum_{j=1}^{4} f_9(x_j) &= -\frac{3110526751135746726034186747}{837495675580021738641512876201}<0.
\end{aligned}
$$

Consequently $x\in\mathcal I_8^4$ and $x\notin\mathcal I_9^4$. The inclusion asserted by `claim` at $m=4$ and $n=8$ would carry the first membership into the second set, contradicting its strict positivity condition.

## Falsifier

The proposed witness would fail if a coordinate were nonpositive, its product differed from one, its sum at exponent eight were nonpositive, or its sum at exponent nine were positive.

## Evidence

Exact rational arithmetic verifies the product and both displayed sums. The Lean proof checks the strict inequalities and the product-one condition. The source note is `Library/Estimation/sujsuntinukulchesneau2026damascus.md`.

## Triage

- **Proved.** The four-coordinate witness refutes Question (iii) as a universal assertion over positive dimensions and exponents.
- **Exact consequence.** Each appended coordinate equal to one preserves positivity and the product and contributes zero to both sums. The same pair of adjacent exponents gives a failure of inclusion in every dimension at least four.
- **Unresolved here.** The witness concerns dimensions at least four. Conjecture 5.5 concerns dimension three, and the witness also leaves the earliest possible failing exponent in each dimension undetermined. [Question (iii) and Conjecture 5.5](https://arxiv.org/html/2601.00916v4#S5.p19.1)

## ASSUMED-UNVERIFIED

Publication priority and literature completeness remain unverified. Title, topic and citation-index searches found the cited source. The reported manuscript about dimension three was not recovered by exact title. [Literature readings](https://github.com/the-omega-institute/trureturing/issues/41380)
