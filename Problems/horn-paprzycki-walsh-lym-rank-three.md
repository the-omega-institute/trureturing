---
slug: horn-paprzycki-walsh-lym-rank-three
bibkey: hornpaprzyckiwalsh2026lym
doi: 10.48550/arXiv.2612.22488
url: https://arxiv.org/abs/2612.22488v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/LymRankThree/Result.tendsto_minLymWeight_fin
---

# Horn–Paprzycki–Walsh Question 3 at rank three

## Problem

Fix \(K=3\) in Question 3. For each natural \(N\), consider families \(\mathcal F\) of subsets of an \(N\)-element ground set with \(|A|\le3\) for every \(A\in\mathcal F\). Distinct members are incomparable by inclusion, and each subset of the ground set is comparable by inclusion with some member. Define
\[
L_N(\mathcal F)=\sum_{A\in\mathcal F}\binom{N}{|A|}^{-1}.
\]
The target is that the attained minimum of \(L_N\) over these families converges to \(1/2\) as \(N\to\infty\). The family \(\{\varnothing\}\) is admissible at every \(N\). [Section 6, Question 3](https://arxiv.org/html/2612.22488v1#S6) · [Preregistration #44531](https://github.com/the-omega-institute/trureturing/issues/44531)

## Motivation

The cited Corollary 5 gives the limit \(1/2\) for the allowed ranks \(\{2,3\}\). Admitting singletons changes the feasible families and requires a lower bound that holds when the number of vertices outside selected singletons is small. [Corollary 5 source](https://doi.org/10.37236/158)

## Gap

The flat-family result supplies an upper bound for the minimum through rank three. A matching lower bound must hold uniformly over all admissible singleton layers, including families whose remaining vertices form a bounded set.

## Route

A family containing the empty set has weight one. Otherwise remove the vertices whose singletons belong to the family. Let \(m\) be the number of remaining vertices. On them, put an edge on each absent pair. Each selected triple corresponds to six ordered graph triangles, and each selected pair gives two of the ordered nonedges between distinct vertices. Write \(D\) and \(U\) for the ordered edge and triangle counts. Common-neighbor counting and Cauchy–Schwarz yield \(2D^2-m^2D\le mU\).

For \(m>0\), set \(t=m/N\) and \(p=D/m^2\). For \(N\ge3\), the weight is bounded below by
\[
1-t+t^2(1-p)+t^3\max(0,p(2p-1))-1/N.
\]
The pair-count correction is bounded by \(m/N^2\le1/N\). For \(p\le1/2\), the first three terms are at least \(1/2+(1-t)^2/2\). For \(p>1/2\), completing the square bounds the expression before the error by \(1/2\) from below. The case \(m=0\) is covered directly by the rank counts.

For \(N\ge3\), partition the vertices into two balanced parts of total size \(N-1\) and a singleton part. Take the pairs within each large part and the triples meeting all three parts. This is a maximal antichain in the whole lattice. Its weight is at most \(1/2+3/(N-2)\). Together the bounds squeeze the minimum to \(1/2\).

## Falsifier

A sequence of admissible families with limit inferior of the LYM weights strictly below \(1/2\) would refute the target.

## Evidence

Lean verifies the limit in `D5.S3.Combinatorics.LymRankThree.tendsto_minLymWeight_fin`. The publication modules have frozen state with the theorem's dependency and axiom closure. [Lean source](../D5/S3/Combinatorics/LymRankThree/Result.lean) · [Frozen state](../Golden/Frozen/state/D5/S3/Combinatorics/LymRankThree/Result.lean.json) · [Library note](../Library/SetFamilies/hornpaprzyckiwalsh2026lym.md)

## Triage

The theorem addresses the \(K=3\) subproblem of Question 3, with the empty set and singletons among the eligible members. [Section 6](https://arxiv.org/html/2612.22488v1#S6)

## ASSUMED-UNVERIFIED

Prior-resolution coverage beyond the sources inspected for the preregistration remains unverified. [Preregistration #44531](https://github.com/the-omega-institute/trureturing/issues/44531)
