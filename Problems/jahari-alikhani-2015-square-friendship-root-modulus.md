---
slug: jahari-alikhani-2015-square-friendship-root-modulus
bibkey: jaharialikhani2015generalizedfriendship
doi: 10.48550/arXiv.1501.05856
url: https://arxiv.org/abs/1501.05856v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/RatherBookRootRefutation.result
---

# The maximum modulus of square friendship domination roots

## Problem

Somayeh Jahari and Saeid Alikhani, arXiv:1501.05856v1, Section 2, printed p. 6, asks Question 2 as follows.

> What is a good upper bound on the modulus of the roots of $F_{4,n}$?

For each positive integer $n$, $F_{4,n}$ is the union of $n$ copies of $C_4$ with just one vertex $h$ in common. Let $D_n(z)=\sum_S z^{|S|}$ over ordinary dominating vertex subsets $S$, and $R_n=\max\{|z|:z\in\mathbb C,\ D_n(z)=0\}$. The answer is an explicit bound valid for every $n\ge1$ and the sharp leading asymptotic
$$
R_n\le\sqrt3+\min\left\{\sqrt{4n/W(4n)},\sqrt{2n/\log2}\right\},\qquad
R_n\sim 2\sqrt{n/\log n}.
$$
Here $W$ is the positive real inverse of $u\mapsto u e^u$ at positive arguments, and logarithms of positive numbers are natural. The asymptotic ratio is defined for $n>1$. [Original question](https://arxiv.org/pdf/1501.05856v1#page=6)

## Motivation

The finite estimate controls all complex roots for each $n$, and the matching construction determines the scale and leading constant of the largest modulus. The related frozen `RatherBookRootRefutation.result` supplies the common $C_4$ boundary example, which has $R_1=\sqrt6$. The larger books in that theorem use a shared edge. [Related book problem](rather-2026-book-domination-root-conjecture.md)

## Gap

Rather’s Theorem 4.1 in v1 and v2 gives $(r-1)^2\log r\le n$ for $r>1$ in the triangle family $K_1+nK_2$, using its divided root equation $z=-[1-(1+z)^{-2}]^n$. Its leading upper-envelope constant is $\sqrt2$ on the $\sqrt{n/\log n}$ scale. Rather’s Section 5 and the generalized-book journal paper concern books. The cited MathDB solution uses the $n=1$ book boundary. MathDB #329735 asks about the square-flower limiting locus, which is Conjecture 2 on printed p. 7. The checked texts gave no sharp radius for the square flowers. [Rather v1](https://arxiv.org/pdf/2604.08998v1) · [Rather v2](https://arxiv.org/pdf/2604.08998v2) · [Generalized books](https://www.ijmex.com/index.php/ijmex/article/download/419/283) · [MathDB book solution](https://mathdb.com/p/374122) · [MathDB limiting locus](https://mathdb.com/p/329735)

## Route

Splitting according to hub membership gives $D_n=z^n[zA^n+(A-2)^n-1]$ with $A=z^2+3z+3$. Each chosen-hub petal contributes $zA$, each unchosen-hub path contributes $z(A-2)$, and the unchosen hub excludes the choice of every middle vertex alone. This is the specialization of the articulation theorem and also satisfies the original recurrence. At any nonzero root $A(z)\ne0$, since otherwise $(-2)^n=1$. The divided equation is $z+(1-2/A)^n-A^{-n}=0$. Consequently $r\le\exp(2n/|A|)+|A|^{-n}$. The two zeros of $A$ have modulus $\sqrt3$, yielding $(r-\sqrt3)^2\log(r-1)\le2n$ for $r\ge\sqrt3+1$. This gives both finite bounds and the leading upper limit. [Articulation theorem](https://arxiv.org/pdf/1206.5926v2#page=12) · [Full finite-bound proof](../Library/Zeros/jaharialikhani2015generalizedfriendship.md#question-2-and-the-finite-bounds)

For a matching root use $L=\frac12\log(2n)$, $S_n=e^L/\sqrt L$, $u=L-\frac12\log L-i\pi/2+w$ and $z=i e^L/\sqrt u$. For large $n$, $u$ lies in the right half-plane on a neighborhood of any fixed closed $w$-disk, where the square root is holomorphic and positive on the positive real axis. Uniformly on such disks $A=z^2(1+O(\sqrt{L/n}))$ and
$$
n\log(1-2/A)-u=O(L^{3/2}/\sqrt n+L^2/n)=o(1),
$$
using the power-series logarithm at $1$. Divide the equation by $S_n$. Its first term tends to $i$, its second to $-ie^w$ and its third to zero, uniformly, with $e^u/S_n=-ie^w$ exactly. On $|w|=1/4$ the limit has modulus at least $3/2-e^{1/4}>0$. Rouché’s theorem transfers its single simple interior zero to a zero of the normalized equation for every sufficiently large $n$. Since $z$ and $A$ are nonzero on the disk, this produces an actual domination root of modulus asymptotic to $S_n\sim2\sqrt{n/\log n}$. [Full branch, estimates and sharpness proof](../Library/Zeros/jaharialikhani2015generalizedfriendship.md#the-matching-zero)

## Falsifier

A root outside the explicit bound at any positive $n$ would refute the finite estimate. Failure of either limiting inequality for $R_n/(2\sqrt{n/\log n})$ along an unbounded subsequence would refute the sharp asymptotic. The analytic proof requires the chosen branch on a neighborhood of the closed contour, nonvanishing $A$ there, and a strict uniform Rouché inequality. The displayed proof supplies these conditions.

## Evidence

The independent source proof derives the explicit finite bounds in this dossier and obtains the refinement $2n/R_n^2=\tfrac12\log(2n)-\tfrac12\log(\tfrac12\log(2n))+o(1)$. The Mathlib scratch result `FriendRoots.complex_root_exp_bound` proves the direct norm inequality with hypotheses $z\ne0$ and $A(z)\ne0$. `FriendRoots.complex_root_log_bound` uses threshold $r\ge8$ and left factor $r^2-3r-3$. `FriendRoots.complex_root_modulus_bound` proves, over the actual graph enumerator, the uniform bound
$$
r\le\max\{8,\ 1+e^t,\ (3+\sqrt{21+8n/t})/2\}\quad(t>0).
$$
This answers the original upper-bound request in scratch Lean. The written proof establishes the displayed finite Lambert and elementary bounds, the sharp upper asymptotic, the matching root and the denominator refinement. Its logarithmic estimate applies from $r\ge\sqrt3+1$. The explicit Lambert bound can exceed the parameterized Lean bound for a suitable $t$. [Exact Lean boundary](../Library/Zeros/jaharialikhani2015generalizedfriendship.md#lean-verification)

## Triage

Theorem. There is an all-$n$ upper bound and a sharp leading asymptotic. Jahari and Alikhani posed the question. The Codex coordination candidate in #37371 proposed the scaling, constant and Rouché route, and the independent source review verified the analytic proof. The finite estimate in the Lean report is from the separate Codex Lean implementation. Confidence is high in the finite result and in the checked analytic argument. The registered joint forecasts followed the candidate arguments. [Candidate issue](https://github.com/the-omega-institute/trureturing/issues/37371) · [Registration](https://github.com/the-omega-institute/trureturing/issues/37371#issuecomment-7305898346)

## ASSUMED-UNVERIFIED

Global priority remains undetermined. Oboudi’s indexed author summary supplies the coarser general bound $R_n\le1+(2^{3n+1}-1)^{1/3}$ on substitution. Zeydi Abdian and Alikhani’s indexed summary gives the eventual bound $1+\sqrt{2n/\log n}$ for triangles and reports a book-family estimate. Both publisher full texts were inaccessible. Lean verification of the analytic asymptotic and a frozen square-flower resolution binding remain absent. The limiting locus is outside this question. [Oboudi summary](https://zbmath.org/1333.05229) · [Zeydi Abdian–Alikhani summary](https://zbmath.org/8238316)
