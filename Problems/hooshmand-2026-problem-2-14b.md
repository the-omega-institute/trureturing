---
slug: hooshmand-2026-problem-2-14b
bibkey: hooshmand2026infinitesubfactors
doi: 10.48550/arXiv.2604.08724
url: https://arxiv.org/abs/2604.08724v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/HooshmandProblem214b.result
---

# Hooshmand Problem 2.14(b) on finite and infinite maximal runs

## Problem

Find an infinite group $G$ and a single nonempty subset $A$ that admits a finite right subfactor algorithm run and an infinite one, with the stronger requirement that the infinite run be maximal. The first choice is arbitrary. Every later choice $g_j$ avoids $(A^{-1}A)g_i$ for all $i<j$. A finite run ends at the least index for which the translates cover $G$. An infinite run is maximal when the full union of its translates covers $G$. [Problem 2.14(b)](https://arxiv.org/html/2604.08724v1#S2.I8.i2), [§2.2 The RSFA algorithm for infinite groups](https://arxiv.org/html/2604.08724v1#S2.SS2).

求一个无限群 $G$ 及同一个非空子集 $A$，使 $A$ 同时允许一次有限右子因子算法运行和一次无限运行，并满足更强的要求，即该无限运行是极大的。第一项可任取。其后每个 $g_j$ 都避开所有 $i<j$ 的右平移 $(A^{-1}A)g_i$。有限运行在这些右平移首次覆盖 $G$ 的指标处停止。无限运行的全部右平移之并覆盖 $G$ 时，该运行是极大的。[问题 2.14(b)](https://arxiv.org/html/2604.08724v1#S2.I8.i2)，[§2.2 无限群的右子因子算法](https://arxiv.org/html/2604.08724v1#S2.SS2)。

The paper and algorithm definitions share the source identity `hooshmand2026infinitesubfactors`. [Library note](../Library/Semigroups/hooshmand2026infinitesubfactors.md).

## Motivation

The question asks whether greedy choices for one subset can lead to maximal right subfactors of different cardinalities.

## Gap

The preregistration compares Kabenyuk’s instability construction, where $A^{-1}A$ has finite complement, and the finite-group classification. Searches for the source identifier, question number, and mixed finite and infinite right subfactor runs found no prior exact settlement in the checked sources. The Mathesis snapshot has no matching entry in its 256 works, 1,644 nodes, 256 repository mappings, or the archive and discovery indexes of 246 and 247 entries respectively. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/36237), [Kabenyuk](https://arxiv.org/html/2602.22876v1), [Hooshmand and Kabenyuk](https://arxiv.org/html/2610.39463v1), [Mathesis catalog](https://github.com/mathesis-papers/catalog/tree/7ec48382a3388e42e5394e505b8a909c9a639197).

## Route

Take the multiplicative form of $(\mathbb Z/2\mathbb Z)\times\mathbb Q\times\mathbb Q$ and let $A$ consist of the two sheets $(0,t,t^2)$ and $(1,t,t^2+u(t))$, where $u(0)=1$ and $u(t)=t$ for $t\ne0$. In additive coordinates, right-translate membership means that the target minus the choice belongs to the difference set. At zero middle displacement the even differences have last coordinate zero, and the odd differences realize precisely the nonzero rational last coordinates. For nonzero middle displacement $d$, the even differences realize every rational last coordinate by solving $(t+d)^2-t^2=e$.

The origin and $(1,0,0)$ give a legal finite run whose least covering index is $1$. Enumerating the fiber $\{(0,0,r):r\in\mathbb Q\}$ gives an injective infinite run. Each next point witnesses that its preceding finite prefix fails to cover. For each target, the sheet point with the same first two coordinates differs from the origin by an element of the difference set. The remaining vertical coordinate identifies a choice that covers the target.

## Falsifier

A repeated or forbidden choice, a covering proper prefix, or a group element outside the full cover would invalidate the corresponding constructed run. The theorem rules out each failure for the supplied runs.

## Evidence

The result proves both run specifications for the same nonempty subset. [Lean result](../D5/S3/Arith/Additive/HooshmandProblem214b.lean), [Blueprint](../Blueprint/D5/S3/Arith/Additive/HooshmandProblem214b.md), [Reg audit](../Reg/D5/S3/Arith/Additive/HooshmandProblem214b.lean), [Result evidence](https://github.com/the-omega-institute/trureturing/issues/36237#issuecomment-7267661947).

## Triage

The construction answers both existence clauses of Problem 2.14(b), including the maximal infinite case.

## ASSUMED-UNVERIFIED

Literature priority beyond the checked sources remains unverified.
