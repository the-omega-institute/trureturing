---
bibkey: liber2025cyclicprogressions
authors: Benjamin Liber
year: 2025
title: "On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs"
doi: null
url: https://arxiv.org/abs/2509.07926v2
claim: "Conjecture 5.1 asserts that D(mk, nk) is the set of positive divisors of nk at most m for positive m, n and k with m > n and nk ≥ 3."
strata_touched:
  - D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation
license: citation-only
triage: anchor
---

# Benjamin Liber on cyclic Van der Waerden hypergraphs

Benjamin Liber, *On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs*, arXiv:2509.07926v2, 17 September 2025.

## Verified locator

[Versioned record](https://arxiv.org/abs/2509.07926v2)

Section 5, p. 12, states

> Conjecture 5.1. D(mk, nk) = {1 ≤ g ≤ m : g | nk}.

The preceding paragraph specifies positive integers $m,n,k$ with $m>n$ and $nk\ge3$. Section 1.1, p. 1, defines an $\ell$-term cyclic progression as an $\ell$-element set of residues $t+id$ with $0\le i<\ell$, allowing multiple representations. Its common difference is the smallest positive representing step, which lies below $N/2$. Section 1.3, p. 2, takes $D(N,\ell)$ to be the set of values of $\gcd(d,\ell)$ for those common differences. Section 2.1, p. 3, gives the period bound in Lemma 2.2 and credits its forward direction to Berglund. Section 2.2, pp. 3–4, gives the case $n=1$ as Lemma 2.3. [Definitions](https://arxiv.org/pdf/2509.07926v2#page=1) · [Lemma 2.3](https://arxiv.org/pdf/2509.07926v2#page=3) · [Conjecture 5.1](https://arxiv.org/pdf/2509.07926v2#page=12)

## Verification boundary

The source mapping is recorded in [the problem dossier](../../Problems/liber-2025-cyclic-progression-conjecture-5-1.md). Its Lean result address is `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.result`. The exclusion of gcd $2$ uses the repeated residue at indices $0$ and $6$ for modulus $12$, length $8$ and every even step. The literature screen and its limits are recorded in the preregistration. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44695)
