---
slug: alm2024-coprime-transversal-probability
bibkey: aivazidis2023commontransversal
doi: 10.48550/arXiv.2209.00986
url: https://arxiv.org/abs/2209.00986v2
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.result
---

# Common transversal probability of coprime-order products

## Problem

Aivazidis, Loukaki and Müller, *On the common transversal probability in finite groups*, arXiv:2209.00986v2, Problem 5.3, printed p. 37:

> Characterise equality in (4.13). In particular, equality should hold, if (|G|, |K|) = 1 (this seems plausible, and is supported by massive computational evidence).

The coprime-order clause of inequality (4.13) is the binding assertion in [#28636](https://github.com/the-omega-institute/trureturing/issues/28636):

$$
\operatorname{tp}(G\times K)=\min\{\operatorname{tp}(G)^{|K|},\operatorname{tp}(K)^{|G|}\}
\qquad (G,K\text{ finite}, \gcd(|G|,|K|)=1).
$$

Here $\operatorname{tp}(G)=\min_{A\le G}P_G(A)$ and $P_G(A)=|\mathrm{DT}_G(A,A)|/|A|^{[G:A]}$ uses actual two-sided transversal subsets.

### Statement echo

| Source clause | Lean counterpart |
| --- | --- |
| Arbitrary finite groups, including order one | `G K : Type`, `Group G`, `Group K`, `Finite G`, `Finite K` |
| Coprime group orders | `(Nat.card G).Coprime (Nat.card K)` |
| Minimum over every subgroup | `tp`, finite nonempty `Finset.univ.inf'` of the original `P` |
| Literal probability | `TransversalProbabilityMonotone.P` and `commonTransversalProbability` |
| Equality in (4.13) | `result : claim`, with both integer powers and their minimum |

## Motivation

The direct-product comparison relates the minima of actual finite-group transversal probabilities to the decomposition of their subgroup lattices. The original normalized factorial product belongs to `TransversalProbabilityMonotone`. The coprime subgroup splitting is supplied by `SubgroupConjugacyRatio.subgroupProductEquiv`.

## Gap

Haobo Ma and Wenlin Zhang already proved the coprime assertion in their research note *Normal-extension monotonicity: Problem 5.2 of Aivazidis, Loukaki and Müller*, Section 4, Corollary 7. The supplied original `note.tex` has SHA-256 `9018aa41822dc655bc91fea965ddbdbd66532ebc217166d7fb5642a9c0361c11`. The new delivery is a formalization of their existing proof under #28636. The general equality characterization in Problem 5.3 remains unresolved in this scope.

## Route

For $s,t>0$ write $f(s)=s!/s^s$. The row-then-column permutation map into the permutations of an $s$ by $t$ grid is injective. Its second coordinate determines the row permutations, and surjectivity of each row permutation then determines the column permutations from the first coordinate. Counting gives

$$
(t!)^s(s!)^t\le (st)!,\qquad f(s)^t f(t)^s\le f(st).
$$

The double-coset relation for $A\times B$ holds exactly when both coordinate double-coset relations hold. The equivalence of left coset quotients restricts to the fibres of the maps to double cosets. Thus every component size for the product subgroup is $s_dt_e$ for precisely one pair of double cosets. Reusing the normalized component product formula gives

$$
P_{G\times K}(A\times B)=\prod_{d,e} f(s_dt_e)
\ge P_G(A)^{[K:B]}P_K(B)^{[G:A]}.
$$

This uses $\sum_d s_d=[G:A]$ and $\sum_e t_e=[K:B]$. For the trivial subgroup every component size is one. Consequently
$P_{G\times K}(A\times 1)=P_G(A)^{|K|}$ and
$P_{G\times K}(1\times B)=P_K(B)^{|G|}$.
The minima in the two factors are attained, giving both upper bounds.

For the lower bound put $M=\min(\operatorname{tp}(G)^{|K|},\operatorname{tp}(K)^{|G|})$. If $A,B$ are nontrivial then $2[K:B]\le |K|$ and $2[G:A]\le |G|$. All probabilities lie in $[0,1]$. Hence

$$
M\le P_G(A)^{2[K:B]},\qquad M\le P_K(B)^{2[G:A]}.
$$

Multiplying gives $M^2\le(P_G(A)^{[K:B]}P_K(B)^{[G:A]})^2\le P_{G\times K}(A\times B)^2$. Taking the nonnegative order reflection of squaring proves the desired lower bound using only natural powers. When either coordinate subgroup is trivial, its exact axis identity gives the bound directly. Finally, coprimality identifies each subgroup with the product of its projections.

## Falsifier

The proof requires the injectivity of the grid map, the double-coset and fibre equivalences, the literal normalized probability and the actual finite-subgroup minimum. Each is checked by Lean on the proof path to `result`.

## Evidence

The formal candidate is `D5.S3.FiniteGroups.TransversalProbability.CoprimeProduct.result`. The two dependencies and the new module compile with the selected Lake build. The axiom closure of the result is `[propext, Classical.choice, Quot.sound]`. The scoped report and emitted Blueprint mirror are available. Escape registration of the type-varying finite-group pair equality remains unfinished under the [source-binding disclosure](https://github.com/the-omega-institute/trureturing/issues/28636). The source-bound readout still needs a faithful bridge across the explicit group dictionaries.

The previous ALM results are recorded in [Problem 5.2](alm2024.md) and [Problem 5.6](alm2024-factorial-product-uniqueness.md), and the common [source note](../Library/FiniteGroups/aivazidis2023commontransversal.md).

## Triage

### What the settlement shows

| Item | Evidence |
| --- | --- |
| Factorial grid inequality and rectangular product bound | Kernel-checked private helpers for arbitrary rectangular subgroups |
| Both exact axis identities and attainment of their upper bounds | Kernel-checked, including trivial groups |
| Coprime-order equation | Kernel-checked candidate on the entire finite-group domain |
| General classification of equality in (4.13) | Open in this delivery |

## ASSUMED-UNVERIFIED

Worldwide literature priority and the full equality classification are outside the formalization claim. The supplied Ma–Zhang source is credited as the existing proof.
