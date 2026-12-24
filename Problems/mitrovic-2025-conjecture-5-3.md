---
slug: mitrovic-2025-conjecture-5-3
bibkey: mitrovic2025linearfunctionposet
doi: 10.48550/arXiv.2504.20975
url: https://arxiv.org/abs/2504.20975v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification
---

# Mitrović’s Conjecture 5.3 on compatibility fibers

## Problem

Let $P$ be a finite poset. A listing $\omega$ is a bijection from the positions to the elements of $P$. A composition of $|P|$ is compatible with $\omega$ if the consecutive blocks of those lengths list their induced subposets in linear-extension order. Let $l_1,\ldots,l_k$ be the numbers of listings realizing each distinct compatible family. Conjecture 5.3 asserts that the number $A(P)$ of order automorphisms equals $\min_i l_i$ for every finite poset. [Compatibility, p. 8](https://arxiv.org/pdf/2504.20975v1#page=8) · [Conjecture 5.3, p. 24](https://arxiv.org/pdf/2504.20975v1#page=24)

## Motivation

Applying an automorphism preserves every comparison within each block, so its action on listings preserves the compatible family. Because a listing contains every element, this action is free. Thus every automorphism orbit consists of $A(P)$ listings and lies inside one compatibility fiber. [Section 5](https://arxiv.org/pdf/2504.20975v1#page=24)

## Gap

The equality requires at least one compatibility fiber to consist of a single automorphism orbit. A fiber may combine several orbits if the induced-block conditions do not distinguish their listings.

## Route

Use the six-element poset with strict arrows $0<4$, $0<5$, $1<3$ and $2<3$. An internal cut at zero-based index $c$ separates positions $i<j$ exactly when $i\le c<j$. The induced-block condition holds exactly when the cuts separate every reversed arrow. Enumerate all permutations of the six labels and all subsets of the five internal cuts. The sequence of compatibility decisions over these subsets characterizes the compatible family.

## Falsifier

The poset has four automorphisms and every compatible family occurs at least eight times. The listing $(4,1,2,3,0,5)$ realizes a family with exactly eight listings, so the minimum in the conjecture is eight.

## Evidence

The Lean module defines the closed conjecture and proves its literal negation. It proves that the induced-block and reversed-arrow tests agree and uses kernel reduction to count the automorphisms and the listings per family. [Lean module](../D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.md)

## Triage

The six-element poset refutes the universal equality. [Lean result](../D5/S3/Combinatorics/Poset/MitrovicConjectureFiveThreeRefutation.lean) · [Issue #44890](https://github.com/the-omega-institute/trureturing/issues/44890)

### What the settlement shows

On three occupied positions $p<q<r$, a fork with a unique minimum at $p$, $q$ or $r$ imposes, respectively, no cut, a cut in $[p,q)$ or a cut in $[q,r)$. In the last case a cut in $[q,r)$ also separates $p$ from $r$. A fork with a unique maximum at $r$, $p$ or $q$ imposes the same three respective conditions. Exchanging the triples occupied by the two forks and matching these conditions preserves the compatible family. Every automorphism preserves each component, so the exchanged listing belongs to a different orbit. This explains the uniform lower bound certified by the enumeration.

The inequality $A(P)\le l_i$ preceding the conjecture still holds for every fiber. In fact, each $l_i$ is divisible by $A(P)$ by the free action. The equality holds for an individual poset exactly when some compatibility fiber is a single orbit. The formal result concerns the failure of the universal equality in Conjecture 5.3.

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature search remains undetermined. [Issue #44890](https://github.com/the-omega-institute/trureturing/issues/44890)
