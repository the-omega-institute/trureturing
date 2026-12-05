---
slug: charlier-et-al-2019-nyldon-forbidden-prefix
bibkey: charlier2019nyldon
doi: 10.48550/arXiv.1804.09735
url: https://arxiv.org/pdf/1804.09735v2
triage: theorem
motivation_gids:
  - D5/S1/Words/Complexity/LyndonBrackets/LyndonFactorizationUnique
---

# A forbidden Nyldon prefix outside Proposition 9

## Problem

> Characterize the language of forbidden prefixes. In particular, prove or disprove that there are other forbidden prefixes than those given by the family $F$ of Proposition 9.

The second sentence asks whether there exists a finite prefix $p$ outside $F$
such that for every finite extension $u$, including the empty extension, $pu$
is not Nyldon. A witness over the ordered alphabet $0<1$ gives an affirmative
answer. [Open Problem 11, arXiv v2, p. 6](https://arxiv.org/pdf/1804.09735v2#page=6)

## Motivation

The Lyndon factorization in the motivation module is nonincreasing. Nyldon
factorization uses a nondecreasing lexicographic order and recursive Nyldon
membership. The first factor is relevant here because every prefix in $F$
forces one first factor across all extensions. [CPS source note](../Library/Rewriting/charlier2019nyldon.md)

## Gap

Proposition 9 proves sufficiency. Its condition requires a decomposition
$p=p_1p_2p_3$ with $p_1$ Nyldon and $p_1\le_{\mathrm{lex}}p_2$, such that for
every finite word $u$ and every Nyldon factorization $(n_1,\ldots,n_k)$ of
$p_2p_3u$ with a first factor, $|n_1|\ge |p_2|$. The existence subquestion
requires ruling out every such decomposition for a prefix whose forbiddenness
holds for extensions of arbitrary length. [Proposition 9, arXiv v2, p. 5](https://arxiv.org/pdf/1804.09735v2#page=5)

## Route

The right-to-left scan inserts each letter before the factorization of the
suffix, merging while the new first factor is greater than its neighbor.
The Lean proof identifies singleton outputs with recursively defined Nyldon
words by induction on length. It also proves that the scan produces the
unique nondecreasing Nyldon factorization.

For every suffix $u$, the scan of $1000100101u$ starts with $1000$ or
$1000100$. Either first factor is shorter than the original prefix, which
rules out a singleton output. If $p$ belongs to $F$, then $p_2$ is a prefix
of the first factor of $p_2p_3u$ by the length bound. Consequently $p_1$
can be prepended as the first factor of $pu$ for every $u$. The empty
extension and the extension $0$ give different first factors, ruling out
membership in $F$.

## Falsifier

A binary extension making $1000100101u$ Nyldon, or a decomposition satisfying
all the conditions of Proposition 9 for $1000100101$, would refute the stated
witness. The first-factor argument rules out both possibilities.

## Evidence

`D5/S1/Words/Forbidden/NyldonPrefix.result` proves the existential statement
with $p=1000100101$. The Lean module computes the factorizations
$(1000100,101)$ for the empty extension and $(1000,1001010)$ for extension
by $0$. [Lean module](../D5/S1/Words/Forbidden/NyldonPrefix.lean) ·
[Issue #37002](https://github.com/the-omega-institute/trureturing/issues/37002)

## Triage

### What the settlement shows

By `D5/S1/Words/Forbidden/NyldonPrefix.result`, the family $F$ is a strict
subset of the binary forbidden-prefix language. The mechanism is the
combination of a uniform bound on the first factor's length with variation
of the first factor under extension. Proposition 9 still gives a sufficient
condition. A characterization of the entire language, including the rest of
the binary complement of $F$ within the forbidden-prefix language, remains
open here.

## ASSUMED-UNVERIFIED

Minimality of the ten-letter witness and the absence of other published
settlements beyond the available sources are unverified.
