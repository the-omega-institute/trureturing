---
slug: shah-2026-bruhat-slide
bibkey: shah2026scnp
doi: 10.48550/arXiv.2611.37903
url: https://arxiv.org/abs/2611.37903v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.result
---

# Shah's Open Problem 3 on Bruhat slides

## Problem

Kian C. Shah, *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*, [Open Problem 3](https://arxiv.org/html/2611.37903v1#Thmproblem3), p. 12:

> Are slides general: for an arbitrary bad pair, are there always two competing chains which differ by moving one step from the beginning to the end, as in Example 4.2?

The question ranges over every rank and every comparable pair in strong Bruhat order. For a cover swapping positions $a<b$, the label is $x_a+\cdots+x_{b-1}$. A bad pair has no saturated chain whose product support equals the union of the product supports of all saturated chains between the endpoints. A competing chain has a componentwise minimal vector of counts of labels wholly contained in each contiguous variable window. A slide preserves the remaining position swaps in order and moves the first swap of values to the end.

## Motivation

A slide can exhibit two incomparable supports while preserving the intermediate position swaps. The question asks whether it occurs among competing chains in every interval where no single chain realizes the whole support.

## Gap

The primary source gives a slide in Example 4.2 and poses the universal question in Open Problem 3. The [literature screen in issue #36304](https://github.com/the-omega-institute/trureturing/issues/36304) records the checked source, supplement, related work and search limits.

## Route

Take $u=12435$ and $w=53142$ in $S_5$. A cover swaps increasing entries with no intervening value strictly between them. Enumerate those swaps and extend paths by one cover until they reach length six. Checking all covers on $S_5$ shows that they preserve the carrier and increase the inversion count by one. The endpoints have inversion counts 1 and 7, so all saturated paths between them occur in the enumeration.

To expand each product support, choose a variable from each label and increment its exponent. The exponent vectors $(1,2,0,3)$ and $(4,1,0,1)$ occur in chain supports. Every enumerated chain lacks at least one of them. This proves badness directly from the product supports.

The componentwise comparison uses one coordinate per nonempty contiguous window. Grouping identical vectors preserves their minimal elements. Among the chains with minimal vectors, no five-swap tail equals a five-swap prefix. Any slide would require such an equality, regardless of the final swap.

## Falsifier

The witness fails if the endpoints admit no saturated chain, if a chain contains the full support union, or if two competing chains form a slide. The Lean adequacy proofs link the finite checks to the general definitions, including arbitrary saturated paths between the witness endpoints.

## Evidence

The declaration `D5.S0.Certificates.Combinatorics.ShahBruhatSlideRefutation.result` has type `¬ claim`. The proof uses list permutations, the cover and path enumeration, monomial support expansion, and the window-vector comparison.

## Triage

The interval $[12435,53142]$ refutes the universal slide assertion. It excludes even the relation obtained by allowing an arbitrary final position swap while preserving the middle sequence.

## ASSUMED-UNVERIFIED

Publication priority beyond the sources covered by the literature screen remains unverified. The screen could not retrieve forward citations through OpenAlex.
