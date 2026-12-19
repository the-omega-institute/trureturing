---
bibkey: khamsehsafareh2026doublestars
authors: Amir Khamseh and Mohammad Hassan Safareh
year: 2026
title: On (t-1)-chromatic Ramsey number of double stars
doi: 10.48550/arXiv.2612.18292
url: https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1
claim: "Problem 9.1 asks for the least balanced leaf count with strict Ramsey excess and for equality in the remaining balanced cases. Problem 9.2 asks, separately from the limit, whether larger hosts give a linear Ramsey excess."
strata_touched:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLowerBound
license: citation-only
triage: anchor
---

# On the (t−1)-chromatic Ramsey number of double stars

Amir Khamseh and Mohammad Hassan Safareh, arXiv:2612.18292v1 [math.CO],
11 December 2026. [Version 1](https://arxiv.org/html/2612.18292v1)

The graph $D(a,b)$ has an edge joining its two centers, with $a$ pendant
edges at one center and $b$ at the other. A copy preserves the edges of
this graph. Additional edges among its image vertices are allowed.
A copy uses at most two of the three host colors exactly when it misses
some color. [Definition and notation](https://arxiv.org/html/2612.18292v1#S1)

## Verified locator

[DOI](https://doi.org/10.48550/arXiv.2612.18292)

- Section 1, Definition 1.1, gives the color-omission Ramsey number. [Definition 1.1](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem1)
- Section 1, Theorem 1.3, gives strict excess for $a\in\{10,15\}$ and all $a\geq28$. [Theorem 1.3](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem3)
- Section 2, Lemma 2.2, gives the embedding criterion. [Lemma 2.2](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem2)
- Section 3, Theorem 3.1, gives the one-leaf boundary used in Problem 9.1. [Theorem 3.1](https://arxiv.org/html/2612.18292v1#S3.Thmtheorem1)
- Section 9, Problem 9.1, asks for the first strict excess and the remaining balanced equality cases. [Problem 9.1](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1)
- Section 9, Problem 9.2, second sentence, asks about linear excess from larger hosts. [Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)

Lemma 2.2 gives the embedding criterion. At $a=b$ and host order $2a+2$,
the slack is zero. Two distinct centers must be joined by an edge of a
different color, each has degree at most $a$ in the omitted color, and
the two omitted-color neighbor sets are disjoint.
[Lemma 2.2](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem2)

## Published questions

The first sentence of Problem 9.1 asks for the least $a$ for which the
three-color Ramsey number with one omitted color exceeds $2a+2$.
At that host order every copy of $D(a,a)$ is spanning.
[Problem 9.1](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1)

The second sentence asks about equality at the spanning order for
$2\leq a\leq9$ and for $a\in\{11,\ldots,27\}\setminus\{15\}$.
[Problem 9.1](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1)

Problem 9.2 asks whether larger colorings give a lower bound of the form
$(2+\delta)a$ for a positive constant $\delta$. It also asks about the
limit and the scope of Question 1.2.
[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)

## Repository results

`SixLeafWitness.exists_six_witness` supplies the 14-vertex coloring used in
the blow-up. It avoids every spanning copy of $D(6,6)$ that omits a color.
`Problem91.result` gives the least leaf count with strict excess as six by
excluding each positive count below six. The Ramsey number is $2a+2$ for
$2\leq a\leq5$, and
`BlowupLowerBound.exists_no_spanning_copy` gives strict excess for every
$a\geq6$ by restriction from the blow-up order.
[Problem 9.1 dossier](../../Problems/khamseh-safareh-balanced-double-star-minimum.md)

For every $a\geq13$, `BlowupLowerBound.exists_blowup_linear_excess` gives an
avoiding coloring on $N=2a+1+\lfloor(2a+1)/13\rfloor>2a+2$ vertices.
The bound $R^3_2(D(a,a))\geq N+1>(2+2/13)a$ answers the linear-excess
question.
[Problem 9.2 dossier](../../Problems/khamseh-safareh-2026-problem-9-2-linear-excess.md)

`RamseyLimit.ramsey_ratio_tendsto` proves that the balanced Ramsey ratio
converges to $\sup_{m\in\mathbb N,\,m\geq 2}(R(m-1)-1)/m$, with natural
subtraction before coercion and division in the reals. The frozen
`RamseyUpperBound.ramsey_ratio_sup_le_five_halves` gives the upper endpoint
$5/2$. The frozen `RamseyLowerBound.sixteen_sevenths_le_ramsey_ratio_sup`
gives the lower endpoint $16/7$. The exact numerical value remains open.
[Problem 9.2 limit dossier](../../Problems/khamseh-safareh-2026-problem-9-2-limit-existence.md)
