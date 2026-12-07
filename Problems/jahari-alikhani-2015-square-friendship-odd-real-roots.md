---
slug: jahari-alikhani-2015-square-friendship-odd-real-roots
bibkey: jaharialikhani2015generalizedfriendship
doi: 10.48550/arXiv.1501.05856
url: https://arxiv.org/abs/1501.05856v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/RatherBookRootRefutation.result
---

# The real domination roots of square friendship graphs with odd petal count

## Problem

Somayeh Jahari and Saeid Alikhani, arXiv:1501.05856v1, Section 2, printed p. 6, states Conjecture 1 as follows.

> For every odd natural number $n$, no nonzero real number is a domination root of $F_{4,n}$.

For each positive integer $n$, the finite simple graph $F_{4,n}$ consists of $n$ four-cycles sharing one vertex $h$ and otherwise disjoint. Its order is $3n+1$. The parity condition is on the number of petals. Its ordinary domination polynomial is $D_n(x)=\sum_S x^{|S|}$ over vertex subsets $S$ meeting each closed neighborhood. The exact conclusion is $D_n(x)=0$ if and only if $x=0$ for all real $x$ and all positive odd $n$. [Original definition and conjecture](https://arxiv.org/pdf/1501.05856v1#page=6)

## Motivation

The analogous triangle theorem starts from a different enumerator. Here a middle vertex lies at distance two from the hub, and the product of local path choices has to account for domination of the hub. The frozen `RatherBookRootRefutation.result` supplies the nearby $C_4$ boundary check for a shared-edge family. Its role here is motivation from the common base graph. [Related book problem](rather-2026-book-domination-root-conjecture.md)

## Gap

The source supplies the square-flower recurrence and asks for an all-odd proof beyond plotted cases. The triangle result of Alikhani, Brown and Jahari, Theorem 2, and Jahari and Alikhani’s 2018 Theorem 3.1 use $K_1+nK_2$. Rather’s Theorem 3.1 treats the even triangle case, and his Section 5 treats shared-edge books. MathDB #329734 indexes the exact square-flower conjecture and lists zero posted solutions. The checked sources gave no equivalent proof for this conjecture. [Triangle proof](https://arxiv.org/pdf/1401.2092v2) · [2018 paper](https://www.ejgta.org/index.php/ejgta/article/download/400/pdf_62) · [Rather v2](https://arxiv.org/pdf/2604.08998v2) · [MathDB #329734](https://mathdb.com/p/329734)

## Route

In each petal label the cycle $h,a_i,b_i,c_i,h$. When $h$ is chosen, each triple must contribute a nonempty subset to dominate $b_i$, giving weight $X=x^3+3x^2+3x$ per petal and weight $x$ for $h$. With $h$ absent, the path on the three remaining vertices is dominated by $\{b_i\}$, any pair, or the triple, giving $Y=x^3+3x^2+x$ per petal. Subtract the single product choice $\{b_i:1\le i\le n\}$ because it leaves the hub undominated. Consequently, for $A=x^2+3x+3$ and $B=A-2$,
$$
D_n(x)=xX^n+Y^n-x^n=x^n\bigl(xA^n+B^n-1\bigr).
$$
The formula specializes the prior articulation theorem and also solves the source recurrence. [Kotek et al., Definition 4.1 and Theorem 4.2](https://arxiv.org/pdf/1206.5926v2#page=12) · [Jahari–Alikhani, Theorem 4](https://arxiv.org/pdf/1501.05856v1#page=4)

For $x>0$ the enumerator is positive. For $-3\le x<0$, the odd power preserves $B\le1$, and $xA^n<0$ since $A=(x+3/2)^2+3/4>0$. For $x<-3$, $1<B<A$ and $x<-1$, so the bracket is strictly less than $-A^n+B^n-1<0$. Since $x^n<0$ on the negative axis, $D_n(x)>0$ there too. At $x=0$ the displayed factor gives a zero. The bracket has derivative $3^n+3n$ at zero, giving multiplicity $n+1$. [Full proof](../Library/Zeros/jaharialikhani2015generalizedfriendship.md#conjecture-1)

## Falsifier

A positive odd $n$ and a nonzero real $x$ with $D_n(x)=0$ would refute the original claim. The correspondence to the paper requires shared vertices only at $h$ and ordinary closed-neighborhood domination. At $n=1$, the six pairs, four triples and full set give $x^2((x+2)^2+2)$, which is positive away from zero on the real line.

## Evidence

Mathlib scratch declarations `FriendRoots.squareFriendship_polynomial` and `FriendRoots.squareFriendship_eval` prove the graph-to-polynomial identity over any commutative coefficient ring. The graph is `SimpleGraph (Option (Fin n × Fin 3))`, with one hub and three vertices per petal. Its domination predicate checks every vertex against the actual closed neighborhoods and its weight sum ranges over the genuine subsets. `FriendRoots.odd_real_root_iff_zero` proves the exact equivalence on this graph for all odd $n$. The independent source proof also checked the closed-expression real-root equivalence. The scratch axiom closure is contained in `{Classical.choice, Quot.sound, propext}`. [Lean scope](../Library/Zeros/jaharialikhani2015generalizedfriendship.md#lean-verification)

## Triage

Theorem. The all-odd assertion is proved in full, including $n=1$. Jahari and Alikhani posed it. The `Pro47` GPT Pro search proposed the specialization of the known count and the two-interval sign argument. The independent source review checked both, and the separate Codex Lean implementation gave an end-to-end scratch proof. Confidence in the mathematical result is high. The registered probabilities are joint forecasts of later verification on the two already supplied candidates. [Candidate issue](https://github.com/the-omega-institute/trureturing/issues/37371) · [Registration](https://github.com/the-omega-institute/trureturing/issues/37371#issuecomment-7305898346)

## ASSUMED-UNVERIFIED

The bounded literature screen leaves global priority undetermined. The Zeydi Abdian–Alikhani journal full text was inaccessible and its indexed summary concerns triangles and shared-edge books. The all-even square-flower classification is outside this conjecture. The scratch result has no frozen resolution binding. [Indexed journal summary](https://zbmath.org/8238316)
