---
slug: johnson-ravi-problem-7-1-small-shift-maximum
bibkey: johnsonravi2026additive
doi: 10.48550/arXiv.2611.37848
url: https://arxiv.org/abs/2611.37848v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/RepresentationFunction.repCount_total_mass
---

# Johnson–Ravi Problem 7.1 for four through six shifts

## Problem

Johnson and Ravi ask in Problem 7.1 of *The additive triple spectrum in F₃ⁿ* whether the proposed lower construction is the exact value of the mixed additive triple maximum. In this restriction, $s\in\{4,5,6\}$, $n\ge3$, $0<t<3^n$, and $r=t\bmod9$ is nonzero. For $A,B\subseteq\mathbb F_3^n$ with $|A|=s$ and $|B|=t$, count ordered triples $(a,b,b')\in A\times B\times B$ satisfying $a+b=b'$. The target is the greatest element of the set of attainable counts, equal to

$$s(t-r)+r^2-(9-s)\max\{0,r-3,2r-9\}.$$

[Problem 7.1](https://arxiv.org/html/2611.37848v1#S7.Thmtheorem1.2)

## Motivation

The published Proposition 5.1 already constructs the lower endpoint. Remarks 5.4 and 5.5 give equality at the two endpoint residues and at $s=4$, $r=6$. As with the ordered representation count, grouping the solutions by a fixed parameter expresses the count as a sum of fibre cardinalities. Grouping by shifts instead of by sums yields translation scores. Symmetry concentrates the upper bound into two independent directions for four or five shifts. For six shifts it leaves one additional direction, so each coset is a plane or a cube.

## Gap

Theorem 5.3 gives the general upper bound $\min\{t^2,st-s+1\}$. At multiples of three, Proposition 7.4 excludes one missing pair for a nonzero shift. If the stabilizer is trivial, at least $s-1$ shifts each lose at least two pairs. If the stabilizer has order three, each intersection is a union of its cosets. At least $s-3$ shifts then lose at least three pairs. These bounds give deficits of at least three at size four and at least six at size five for residues three and six. The sharp upper coverage at residues two, four, five and seven includes cases beyond the small and complementary endpoints. [Published bounds](https://arxiv.org/html/2611.37848v1#S5) · [Proposition 7.4](https://arxiv.org/html/2611.37848v1#S7.Thmtheorem4)

## Route

For fixed $B$, let $c(a)=|B\cap(B-a)|$. The zero shift has weight $t$, and $c(a)=c(-a)$. An optimizer at $s=4$ uses $0,u,-u,v$, while at $s=5$ it adds $-v$. The two directions span a plane $H$ of nine points and preserve every affine $H$-coset. In an $m$-point intersection with one coset, count partially occupied lines parallel to $u$ and $v$. The exact finite occupancy minima are

$$D_4(m)=(0,3,4,3,5,5,3,4,3,0),$$
$$D_5(m)=(0,4,6,6,8,8,6,6,4,0)$$

for $m=0,\ldots,9$. Their residue subadditivity gives a coset contribution at most $sm-D_s(m\bmod9)$ and hence the global upper bound $st-D_s(r)$. The full-coset and one-partial-coset construction attains it, which simplifies to the displayed formula.

For six shifts choose zero, the two best opposite pairs and a representative $w$ of the next pair. In rank two the sum over all nine shifts is $m^2$, since each ordered pair determines its shift. Each omitted shift has three lines of length three. A line of occupancy $k$ contributes $\binom{k}{2}$, which is at least $k-1$ and $2k-3$. The three omitted shifts thus each score at least $c(m)=\max\{0,m-3,2m-9\}$.

In rank three the first five shifts preserve the three horizontal slices. For slice sizes $a,b,c$, the additional shift contributes at most $\min(a,b)+\min(b,c)+\min(c,a)$. Together with the five-shift bounds, this gives a deficit of at least $D_5(a)+D_5(b)+D_5(c)+\max(a,b,c)-\min(a,b,c)$, taking the rows modulo nine. This dominates $D_6((a+b+c)\bmod 9)$ for all three occupancies from zero through nine, where

$$D_6(m)=(0,5,8,9,11,11,9,8,5,0).$$

## Falsifier

An admissible pair with more ordered triples than the formula gives, or an admissible size pair for which the proposed count cannot be attained, would refute the greatest-element assertion.

## Evidence

On an axial line with $k$ occupied points, each unordered occupied pair has one orientation of the designated difference. The deficit $k-\binom{k}{2}$ is one for $k=1,2$ and zero for $k=0,3$. Weight the partial lines by $2$ in direction $u$ and $s-3$ in direction $v$. Complementation preserves both partial-line counts. For occupancies zero and one the nonzero shift counts vanish. At size two the unique pair contributes to at most one direction. At size three a full axial line scores three along its axis and zero across it. In the absence of such a line each direction scores at most one. At size four a full axial line and the fourth point give scores $(3,1)$ or $(1,3)$. In the absence of a full line each direction scores at most two. The initial segments of $(0,u,-u,v)$ and their complements attain the minima.

The minimum positive deficits are three and four, respectively. Twice each minimum is at least the corresponding row maximum, proving subadditivity when both residues are nonzero. A zero residue gives equality. For $t=9q+r$ take $q$ whole cosets and an extremal $r$-point subset of a further coset in two coordinate directions. Since $q<3^{n-2}$, an extra coset is available even when $q$ is one less than the total number of cosets. For residue zero the whole cosets alone give $st$, in agreement with the source's Theorem 4.2. [Theorem 4.2](https://arxiv.org/html/2611.37848v1#S4.Thmtheorem2)

For six shifts the two smallest positive deficits are both five, at residues one and eight. Adding two such residues gives a deficit of at most eight. Every other pair of nonzero residues has combined deficit at least 13, above the maximum deficit 11. In the attaining partial plane coset, fill $q$ horizontal rows and put $\ell$ points in the next row. Each omitted shift advances the row coordinate by one and scores $3\binom{q}{2}+q\ell=c(3q+\ell)$. This realizes the upper bound.

## Triage

### What the settlement shows

The four- and five-shift theorem proves equality for $n\ge3$ and $0\le t<3^n$. The six-shift theorem proves equality for $n\ge2$ and $0\le t<3^n$. The plane argument applies even when the ambient space itself is one plane, and both the empty and zero-remainder cases are included. These theorems settle the stated restrictions of Problem 7.1. The question for larger shift sizes lies outside these theorems. [Four- and five-shift theorem](../Blueprint/D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum.md) · [Six-shift theorem](../Blueprint/D5/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum.md)

## ASSUMED-UNVERIFIED

Forward literature coverage beyond the versioned source and the antecedents identified in the research issues remains incomplete. [Issue #37661](https://github.com/the-omega-institute/trureturing/issues/37661) · [Issue #37775](https://github.com/the-omega-institute/trureturing/issues/37775)
