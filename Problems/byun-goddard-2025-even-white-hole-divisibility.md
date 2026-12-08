---
slug: byun-goddard-2025-even-white-hole-divisibility
bibkey: byungoddard2025onehole
doi: null
url: https://arxiv.org/abs/2502.05918v2
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Schatten/CompoundMatrices
  - D5/S3/Combinatorics/Hankel/SunA006077Blocks
---

# Byun–Goddard Conjecture 2 on even white holes

## Problem

Byun and Goddard state Conjecture 2 in §3, p. 11 of arXiv:2502.05918v2. The preregistration quotes this version and fixes the positive odd dimensions, the even white hole, and the exact modulo-eight target. [Pinned preprint](https://arxiv.org/pdf/2502.05918v2#page=11) · [Preregistration #41617](https://github.com/the-omega-institute/trureturing/issues/41617)

> Except sometimes when $r$ and $c$ are both congruent to 3 modulo 4, the count $a(r, c; h)$ is a multiple of 4 for any even white hole $h$.

Here $a(r,c;h)$ counts near-perfect matchings of the $r\times c$ grid leaving $h$ unmatched, equivalently perfect matchings after deleting $h$. Write $r=2p+1$ and $c=2q+1$. The majority color has equal row and column parities in one-based coordinates, so its even white holes are precisely $h=(2i,2j)$ for $1\le i\le p$ and $1\le j\le q$. [Definitions on p. 7](https://arxiv.org/pdf/2502.05918v2#page=7)

The exact congruence for these holes is
$$
a(r,c;h)\equiv
\begin{cases}
2(-1)^{(pq-1)/2} & \gcd(r+1,c+1)=4,\quad i,j\text{ both odd},\\
0 & \text{otherwise}
\end{cases}
\pmod 8 .
$$
The gcd condition forces both sides to be $3\bmod 4$ and makes $p$ and $q$ odd. The residue is $2$ for $pq\equiv1\bmod4$ and $6$ for $pq\equiv3\bmod4$. Both residues are $2\bmod4$, so four fails to divide the count at exactly the holes whose one-based board coordinates are both $2\bmod4$ on boards with $\gcd(r+1,c+1)=4$. In particular, an odd board has an even white hole that fails divisibility by four if and only if $\gcd(r+1,c+1)=4$. In that case $(2,2)$ is one such hole. At every other even white hole the count is divisible by eight. This proves Conjecture 2, since either side being $1\bmod4$ rules out the gcd condition.

## Motivation

The exact residue identifies which even white holes give counts divisible by $2$ exactly once and which give counts divisible by $8$. The frozen Cauchy–Binet theorem evaluates a sum of squared incidence minors, and the frozen cross-block determinant identity lifts the reduced grid's binary determinant to a signed residue modulo $4$. [Compound matrices](https://github.com/the-omega-institute/trureturing/blob/a68b924f7e32964501c33069db8ccf17fb2bb483/D5/S3/Quantum/Schatten/CompoundMatrices.lean) · [Cross-block determinant](https://github.com/the-omega-institute/trureturing/blob/a68b924f7e32964501c33069db8ccf17fb2bb483/D5/S3/Combinatorics/Hankel/SunA006077Blocks.lean)

## Gap

The pinned preprint's Theorem 4 gives a parity classification for white holes in odd rectangles. Its concluding conjecture asks for divisibility by $4$ for even white holes subject to the stated exception. The bounded literature comparison located related work by Qihang Wang. His Theorem 2.2 treats admissible noncentral holes on a central row or column of an odd square, a range restricted to squares and central axes. The comparison identified no prior general solution for arbitrary odd rectangles and even white holes. [Byun–Goddard, pp. 7 and 11](https://arxiv.org/pdf/2502.05918v2#page=7) · [Wang, Theorem 2.2](https://doi.org/10.5281/zenodo.22088828) · [Issue #41617](https://github.com/the-omega-institute/trureturing/issues/41617)

## Route

1. Each black cell labels one primal edge and its paired dual edge. A matched domino chooses the primal or dual edge and its incident white endpoint as the tail. Partition the matchings by the set $S$ of labels assigned to the dual side. A fiber consists of a supported primal tail bijection on the complementary labels and a supported dual tail bijection on $S$. The dual tails range over the live bounded faces, with the outer and deleted faces grounded. Thus every fiber uses a set $S$ of $pq-1$ labels. [Grid encoding](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.lean) · [Assignment fibers](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.lean)
2. Relative to a reference in an inhabited fiber, changing to alternate endpoints gives kernels over $\mathbb F_2$. Let $k$ be the dimension of the primal even-edge space supported on the complement of $S$ and $d$ the dimension of the dual face-potential space with the outer and deleted faces grounded and equal potentials across the labels in $S$. The fiber has $2^k2^d$ matchings. Rectangular exactness identifies the primal space with the dual potential space before imposing the deleted-face value. The supported dual bijection gives a potential taking a nonzero value there, so grounding that face costs one dimension and $k=d+1$ for an inhabited fiber. A positive $d$ then gives a multiple of $8$, and an empty fiber contributes zero. [Fiber congruence](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.lean) · [Restricted exactness](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.lean) · [Root potential](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness.lean)
3. At $d=0$, the binary grounded dual minor is invertible and supplies a supported dual bijection. The complementary primal matrix has only constant vectors in its kernel, which supplies a supported primal bijection by the primal existence lemma. Thus this fiber is inhabited and has two matchings. Its unique supported dual bijection gives one nonzero determinant term with entries of magnitude one, so the squared integer minor is $1$. At positive $d$, binary singularity of this signed incidence minor lifts to integer singularity, so the squared minor is $0$. These weights give the fiber count modulo $8$ as twice the squared minor for every $S$. [Fiber congruence](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.lean) · [Minor and primal kernel bridges](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.lean)
4. Let $D$ be the integer grounded dual incidence matrix, with rows indexed by physical black labels and columns by live faces. Cauchy–Binet sums the squared row minors to $\det(D^{\mathsf T}D)$. Each live face still contributes its four labeled physical sides to the diagonal, including sides incident with a grounded face. Two adjacent live faces share one side with opposite incidence signs. Hence $D^{\mathsf T}D=4I-A_X$, where $A_X$ is the adjacency matrix of the $p\times q$ face rectangle with the corresponding face deleted. The count is congruent to $2\det(4I-A_X)\pmod8$. [Grounded Gram matrix](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.lean) · [Cauchy–Binet step](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.lean)
5. Modulo $4$ the matrix $4I-A_X$ becomes $-A_X$. Unequal checkerboard color classes give determinant zero. For equal classes of size $m$, with cross-color block $B$, the determinant of $-A_X$ is $(-1)^m\det(B)^2$. The square is $0$ or $1\bmod4$ according to whether the deleted adjacency determinant over $\mathbb F_2$ is $0$ or $1$. In the latter case $m=(pq-1)/2$. [Bipartite determinant](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/BoardResidue.lean)
6. If $pq$ is even, the deleted binary adjacency has odd order and is singular by bipartiteness. Otherwise $p,q$ are odd. At $\gcd(p+1,q+1)=2$, the path recurrence with zero boundary values makes the kernel of the full binary adjacency $A$ the span of the indicator $v$ of odd/odd **one-based face** coordinates. For the deleted face $z$, let $E_{zz}$ have a single one at $(z,z)$. If $v_z=0$, then $v$ remains a nonzero kernel vector of $A+E_{zz}$. If $v_z=1$, pairing $(A+E_{zz})x=0$ with $v$ uses symmetry and $Av=0$ to give $v_z x_z=0$. Then $x_z=0$ and $Ax=0$, so $x$ is a multiple of $v$ whose scalar is zero. Thus the updated matrix is nonsingular exactly when $v_z=1$. By additivity in row $z$ and $\det A=0$, the updated determinant equals the determinant with row $z$ replaced by the coordinate row at $z$. Moving that index first in both rows and columns gives a block triangular matrix with diagonal blocks $1$ and the deleted principal minor, so the updated determinant equals the minor's determinant. If the shifted gcd is at least $4$, a second binary kernel vector from the diagonal recurrence allows a nonzero combination vanishing at any chosen face, so every deletion is singular. The deleted determinant is consequently $1$ exactly at shifted gcd two and an odd/odd face. Since $\gcd(r+1,c+1)=2\gcd(p+1,q+1)$, this gives the displayed exception. [Rectangular kernel](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel.lean) · [Deleted minor](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/DeletedMinorParity.lean)

## Falsifier

A positive odd board and an even white hole with count not divisible by $4$ when either side is $1\bmod4$ would refute the original conjecture. Any admissible hole whose count disagrees with the displayed residue would refute the strengthening. Different even white holes on the same board can give different residues, so checks must keep the hole fixed.

## Evidence

The canonical endpoint `ByunBoardResidue.card_boardMatching_modEq_eight` counts perfect matchings of `boardGraph z` for each `z : FaceCell p q`. The source hole $(2i,2j)$ corresponds to the zero-based index $(i-1,j-1)$. The saved exact-statement check reports the endpoint axiom closure `propext`, `Classical.choice`, and `Quot.sound` for the original source snapshot. The rank-one proof has a separate successful scratch check from before the helper removals and visibility changes. The composed Phase A sources await a scoped Lean check. [Lean endpoint](../D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/BoardResidue.lean#L209)

Small boards illustrate all three residues.

| Board | Hole | Count | Residue modulo $8$ |
| --- | --- | ---: | ---: |
| $3\times3$ | $(2,2)$ | $2$ | $2$ |
| $3\times7$ | $(2,2)$ | $30$ | $6$ |
| $3\times7$ | $(2,4)$ | $32$ | $0$ |

The $3\times3$ case leaves an empty face minor with determinant $1$. A side of length $1$ admits no even white hole, so the quantified statement is vacuous there. Every boundary white hole on the original grid is odd white. On a $3\times(2q+1)$ strip with $q\ge1$, the face graph before deletion is a path. The exceptional case is $q$ odd and $j$ odd for $h=(2,2j)$, with the transposed condition for the other strip orientation. On squares, the exception occurs only for $3\times3$ since the shifted original gcd is the side length plus one. For example, every even white hole on $7\times7$ gives residue zero because the shifted gcd is $8$.

## Triage

Theorem. The named open problem is Conjecture 2 of the pinned preprint. The exact residue gives an affirmative resolution for every board and hole in the conjecture. The new mathematical content documented here is the general matching-to-determinant congruence together with its deleted-minor classification. The source paper supplies the conjecture and the preceding parity theorem. [Source note](../Library/LinearAlgebra/byungoddard2025onehole.md)

## ASSUMED-UNVERIFIED

Publication priority and the current worldwide literature status remain unverified. The saved preregistration supplies the issue identity and the quoted preprint target. The journal article's internal numbering is reported by the saved literature review, and the bibliographic note distinguishes that report from the checked preprint. Repository freeze, Scribe emission and the Reg audit binding are pending. [Preregistration #41617](https://github.com/the-omega-institute/trureturing/issues/41617) · [Source note](../Library/LinearAlgebra/byungoddard2025onehole.md)
