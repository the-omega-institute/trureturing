---
slug: ghosh-schwarzentruber-2026-conjecture-38
bibkey: ghoshschwarzentruber2026counting
doi: 10.48550/arXiv.2610.26187
url: https://arxiv.org/abs/2610.26187v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator.result
---

# Recursive and equal-branching tree probabilities

## Problem

Conjecture 38 of the pinned paper, §6.3, p. 16, asserts that for every counting-modal formula $f$, the recursive limit $L_f=\lim_{n\to\infty}\mu'_n(f)$ is an adherence point of the equal-branching sequence $\mu^T_n(f)$. In full, for every $f$, every real $\varepsilon>0$ and every natural $N$ there exists $n\ge\max(1,N)$ with $|\mu^T_n(f)-L_f|<\varepsilon$. Positive indices give the same eventual-tail criterion as indices starting at zero. [Pinned paper, p. 16](https://arxiv.org/pdf/2610.26187v1#page=16)

## Motivation

The frozen binary-tree enumerator shows how labelled-assignment counts distinguish full binary rooted trees with marked covers. It motivates expressing labels and indexed child blocks explicitly in a different rooted-tree counting problem. Here the branching varies, labels are Boolean valuations, and the target is a comparison of two probability limits. The enumerator is a thematic antecedent.

## Gap

The source parity example permits a subsequence of value one. The missing comparison is whether the recursive rule can give one when all sufficiently large equal-branching probabilities tend to zero. The literature scope for this Tier 1 problem is recorded in the linked bibliographic note and preregistration. [Issue #44937](https://github.com/the-omega-institute/trureturing/issues/44937)

## Route

Take distinct atoms $p,q$, $\psi=(\#p=\#q)$ and $\phi=(\#\psi=0)$. The inner equality expands into the conjunction of opposite weak inequalities. The outer equality expands into $-\#\psi\ge0$. Their depths are one and two. Their direct subformula sets are $\{p,q\}$ and $\{\psi\}$.

Section 4.2 defines the probability by the ratio of satisfying labelled trees to all labelled trees. The displayed denominator uses the binary vertex count $2^{d+1}-1$. The defining ratio governs this model with the actual vertex count $\sum_{j=0}^d n^j$ for equal branching $n$ at depth $d$. For branching vector $(r,m)$ from root to leaves, the tree has $1+r+rm$ indexed vertices. Each vertex has four equiprobable labels on $p,q$. Complementing the $q$-subset identifies ties with the $m$-element subsets of two disjoint $m$-element leaf index sets. Thus the inner event has probability $a_m=4^{-m}\binom{2m}{m}$. The disjoint leaf blocks give the outer probability $F(r,m)=(1-a_m)^r$. For example, at $r=m=3$ the defining ratio is $1331/4096$. Using the printed binary count in the denominator would give $1331$. [Pinned paper, §4.2](https://arxiv.org/pdf/2610.26187v1#page=7)

The central-binomial recurrence gives $1/(4m)\le a_m^2\le1/(2m+1)$ for $m>0$. Therefore $a_m\to0$ and $ma_m\to\infty$. For fixed $r$, $F(r,m)\to1$ as $m\to\infty$. On the equal-branching diagonal $F(n,n)\le\exp(-na_n)\to0$.

For the recursive rule, the depth-one identity gives the limiting weight zero for $\psi$. The literal constraint of Definition 26 is that the union of the child events has mass zero. The indexed constraint from Fact 30 gives every individual child event mass zero, which also gives the finite union mass zero. Either makes the no-occurrence event have mass one. The all-false truth table supports a law for both constraints at every fixed positive $r$. Root labels can be marginalized because the outer inequality depends only on the child truth table. Hence $\mu'_r(\phi)=1$ for every positive $r$ under either reading and $L_\phi=1$.

## Falsifier

A mismatch in the interpretation of the indexed labelled trees, the direct-subformula rule, or the claimed quantifiers would invalidate the source correspondence. With those source clauses, tolerance $1/2$ and a cutoff from diagonal convergence give a violation for every $n\ge\max(1,N)$. The positive tail includes arbitrary large branching factors and excludes small exceptional indices.

## Evidence

The Lean source encodes the grammar, the finite truth evaluator, ordered labelled trees at depths zero through two, and the probability law on indexed child truth tables. The finite tree equivalences transport the count ratios. A local-consistency lemma equates evaluation of the outer formula on labelled trees with the root inequality on the indexed truth table. It is used in the finite count, and the recursive probability uses that same root inequality. The truth-table equivalence transports the weights, each marginal, the union event and the root event.

The Lean proposition quantifies over candidate sequences on the two-atom grammar at every modal depth. It requires the §4.2 finite clause through depth two and the recursive clauses at the fixed inner and outer formulas, with a choice of either reading. If the paper's sequences satisfy those clauses, their restriction to two atoms would give such a candidate. The literal utility result is `result : ¬ claim`. The proof shows that the recursive sequence at the witness converges to $1$ and uses this convergence to identify Lean's `limUnder` with that value. The adherence quantifiers fail at that single formula and tolerance, for every branching factor on the chosen tail.

## Triage

- **Proved in the witness model.** The order of limits matters. Equal branching tends to zero, while taking the leaf branching to infinity at each fixed root branching gives one. This establishes the obstruction to the proposed adherence relation.
- **Proved in the witness model.** Either source reading of the recursive constraint gives the same root probability. The argument uses finite nonnegative masses and the limiting weight zero, allowing arbitrary dependence among child truth values.
- **Proved in the witness model.** Every strictly increasing subsequence of positive equal-branching indices also tends to zero, by convergence of the full diagonal.
- **Open here.** The set of formulas for which the recursive limit is an adherence point and conditions on general joint growth of the branching factors remain outside this result.

## ASSUMED-UNVERIFIED

The identification of the paper's prose with the indexed-tree count and the two recursive weight readings is a source interpretation. The recursive correspondence uses only the depth-one identity and the singleton case at depth two. These clauses force an actual limit at the witness. General limit existence is a separate assertion of Theorem 28. The recursive construction for multiple direct subformulas lies outside the proof. The literature search supports a scoped absence of a prior settlement.
