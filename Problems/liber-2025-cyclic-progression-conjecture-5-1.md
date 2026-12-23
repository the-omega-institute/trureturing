---
slug: liber-2025-cyclic-progression-conjecture-5-1
bibkey: liber2025cyclicprogressions
doi: null
url: https://arxiv.org/abs/2509.07926v2
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.result
---

# Liber’s Conjecture 5.1 on cyclic progression steps

## Problem

Benjamin Liber, *On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs*, arXiv:2509.07926v2, §5, p. 12, states

> Conjecture 5.1. D(mk, nk) = {1 ≤ g ≤ m : g | nk}.

The preceding paragraph stipulates positive integers $m,n,k$ with $m>n$ and $nk\ge3$. Section 1.3 defines $D(N,\ell)$ by the values of $\gcd(d,\ell)$ for $\ell$-term cyclic progressions modulo $N$. Section 1.1 takes a progression to be an $\ell$-element set of residues and defines its common difference as “the smallest such positive integer $d$” after imposing $0<d<N/2$. The minimum is over representations of the same set and may use any base. [Conjecture and qualifiers](https://arxiv.org/pdf/2509.07926v2#page=12) · [Definitions](https://arxiv.org/pdf/2509.07926v2#page=1)

## Motivation

Section 5 proposes extending the paper’s multiple-of-the-length setting to moduli $mk$ and lengths $nk$ with a common factor. The proposed equality identifies the gcd values for that extension. Liber says such results would not enhance bounds for $W_c(k,r)$ and could help bound $\chi(mk,nk)$ and the independence numbers of the associated cyclic hypergraphs. [Source](https://arxiv.org/pdf/2509.07926v2#page=12)

## Gap

This is the named tier-1 conjecture preregistered in issue #44695 before the Lean probe. The preregistration reports checks of the arXiv record, “Cyclic Van der Waerden” search, title and identifier searches with correction and counterexample terms, a related preprint on two-colour van der Waerden lower bounds, and repository duplicates by title, identifier and author. The preregistration and independent review found no explicit settlement in the sources they inspected, including the three citing works indexed by Semantic Scholar. OpenAlex reported four citations and returned HTTP 429 for the citing-work list. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44695) · [OpenAlex record](https://openalex.org/W4416068635)

## Route

For modulus $N$, length $\ell$, base $t$ and step $d$, the Lean position function sends $i\in\operatorname{Fin}(\ell)$ to $(t+id)\bmod N$ in $\operatorname{Fin}(N)$. A representation requires $d>0$, injectivity and range equal to the given set. The least-step predicate compares every positive step representing that set, allowing the base to vary. Reduction modulo $N$ and reversal give a step below $N/2$ for every such set in the source range. A zero residue causes an immediate repetition, and the half-modulus step for even $N$ repeats at index 2. This identifies Lean’s minimum with the author’s.

At $(m,n,k)=(3,2,4)$ the conjecture compares $D(12,8)$ to a set containing $2$ since $1\le2\le3$ and $2\mid8$. Any step with $\gcd(d,8)=2$ is $d=2q$, so $6d=12q$. Whatever the base, indices $0$ and $6$ in the eight positions have equal residues. Injectivity would force $0=6$. The forward direction of Liber’s Lemma 2.2 gives the same obstruction through the bound $\ell \le N/\gcd(N,d)$ and credits that direction to Berglund. [Lemma 2.2](https://arxiv.org/pdf/2509.07926v2#page=3)

## Falsifier

An eight-element progression modulo $12$ with a representing step of gcd $2$ with $8$ would falsify the exclusion. A witness to the conjecture’s predicted membership would have to satisfy this condition with the least positive step. The collision rules out every base for every such step.

## Evidence

In `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.lean`, the closed definition `claim : Prop` encodes the literal universal set equality. The settling declaration is `D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.result`, with type `¬ claim`. The proof specializes the equality at $(3,2,4)$, obtains the claimed gcd witness and applies the period obstruction to its representing step. [Lean module](../D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.lean) · [Blueprint](../Blueprint/D5/S0/Certificates/Combinatorics/LiberCyclicProgressionRefutation.md)

## Triage

`admission_basis: open-problem-resolution` under #44695. The proof shape is `bind-only`. The designated `result` uses the `certified-instance` utility basis `refutes` with `claim` as its exact target. The Scribe theorem carries the typed refutation of Conjecture 5.1.

The arithmetic also gives $D(12,8)=\{1\}$ as a mathematical consequence beyond the declared Lean result. Every even step collides at indices $0$ and $6$, so any representing step has gcd $1$ with $8$. The progression with base $0$ and step $1$ realizes $1$, and positivity makes step $1$ minimal. In the special case $n=1$, the conjectured formula is the paper’s Lemma 2.3, whose setting has $nk=k\ge3$. The counterexample uses $n=2$. The collision also excludes gcd $2$ if §1.3 is read as allowing any representing step. The general classification and the proposed chromatic and independence bounds remain unresolved here. [Lemma 2.3](https://arxiv.org/pdf/2509.07926v2#page=3)

## ASSUMED-UNVERIFIED

The literature screen is bounded by the surfaces in #44695. Citing-work coverage and wider publication priority remain unverified. The correspondence between the paper’s definitions and the Lean predicates rests on the source reading and the residue and reversal argument above. The exact evaluation at $(12,8)$ is given by the arithmetic argument above.
