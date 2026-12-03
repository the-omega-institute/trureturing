---
slug: evans-mammoliti-wanless-2021-cayley-subsquares
bibkey: evansmammolitiwanless2021latin
doi: 10.1016/j.jcta.2021.105403
url: https://arxiv.org/abs/1911.05912v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless.conjecture_4_1
---

# Dense rectangles in Cayley tables

## Problem

Evans, Mammoliti and Wanless state Conjecture 4.1 in §4, printed page 9.

> Let L be a Cayley table of a group G. Suppose that R is an αm × βm submatrix of L containing m symbols, where α > ½ and β > ⅔. Then R is contained in an m × m subsquare of L.

For arbitrary groups and finite row and column sets $X,Y$, the number of distinct symbols is $m=|XY|$. The hypotheses are $m<2|X|$ and $2m<3|Y|$. They force $m>0$ and are equivalent to the published bounds on the two ratios. The containing subsquare has row and column sets of size $m$ and uses the original Cayley entries. [Versioned PDF](https://arxiv.org/pdf/1911.05912v2#page=9)

## Motivation

The paper's abelian case and its general-group theorem under a different size condition leave the two strict thresholds for arbitrary groups as the natural extension problem.

## Gap

The paper's Theorems 4.3–4.5, Tao's self-product result, Hamidoune's expansion bound and DeVos's critical-product structure cover related statements. The bounded literature and repository search recorded in the issue found no explicit resolution of the exact general-group statement. [Issue and search scope](https://github.com/the-omega-institute/trureturing/issues/37383)

## Route

The two mixed-product bounds give a common finite difference subgroup $H=X^{-1}X=YY^{-1}$. Counting overlapping translates gives $|H|<2|Y|$. Choose $x\in X$ and $y\in Y$ and translate the factors into $H$. If their normalized product misses a symbol, the complementary product and the finite generating-set expansion bound force whole occupied cosets and give a divisibility contradiction. The normalized product therefore fills $H$. The row and column witnesses are $xH$ and $Hy$, with symbol set $xHy$.

## Falsifier

A counterexample would require both strict bounds and would admit no pair of containing slices of size $m$ that each enumerate exactly the original symbols in every row and column.

## Evidence

The frozen theorem `D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless.conjecture_4_1` constructs the two containing finite sets. Its row and column product equalities give existence of every symbol in each slice. Group cancellation gives uniqueness in both directions.

## Triage

**Proved.** The ambient group can be infinite because the argument constructs a finite subgroup from the finite inputs. The source's Examples 4.1 and 4.2 show that each strict inequality is sharp even for the additive group of integers. The row-equality example uses $X=\{0\}$ and $Y=\{0,1\}$, and the column-equality example uses $X=\{0,1\}$ and $Y=\{-1,0\}$. In both cases the row and column indexed by zero force the containing row and column sets to equal the symbol set. The row indexed by 1 and the column indexed by 1 would then require 2 to be a symbol.

## ASSUMED-UNVERIFIED

Worldwide priority, the original Olson article body and one OpenAlex citing record remain unverified.
