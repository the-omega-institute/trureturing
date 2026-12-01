---
bibkey: przytyckisilvero2024khovanov
authors: Józef H. Przytycki; Marithania Silvero
year: 2024
title: Khovanov homology, wedges of spheres and complexity
doi: 10.1007/s13398-024-01594-z
url: https://arxiv.org/abs/2305.18648v1
claim: Section 9.1 conjectures that the first nonzero framed quantum row of a link of braid index at most four has one of the graded group shapes in Corollary 1.6.
strata_touched:
  - D5/S3/Topology/FourBraidKhovanovCube
  - D5/S3/Topology/FourBraidKhovanovHomology
  - D5/S3/Topology/FourBraidKhovanovResolutions
  - D5/S3/Topology/FourBraidKhovanovCounterexample
license: citation-only
triage: anchor
---

# Khovanov homology, wedges of spheres and complexity

## Verified locator

DOI: 10.1007/s13398-024-01594-z

Source: https://arxiv.org/abs/2305.18648v1

Corollary 1.6, Remark 2.1 and Section 9.1 appear on pages 3, 5
and 36–37 of arXiv v1 and on pages 3, 4 and 32 of the published PDF.

## Scope and conventions

Corollary 1.6 allows the potential extreme framed quantum row of a four-strand
braid diagram to vanish or to have graded group $\mathbb Z$ or
$\mathbb Z[k]\oplus\mathbb Z^r[i]$ with $1\le r\le 3$ and $k\ge i$.
Section 9.1 asks for the same graded list at the first nonzero quantum row of
the link. Corollary 9.2 applies the diagram bound to a Khovanov B-adequate
four-strand presentation.

The closure of the four-strand braid with signed generator indices
$(1,2,1,1,-3,2,2,-3,2,1,2)$ has highest nonzero unreduced integral quantum
row at normalized degree $J=17$. This row has rank two in degree $I=5$
and rank one in degree $I=6$, with zero groups elsewhere. Its potential
top is at $J=21$, and the rows $J=21,19$ are acyclic over $\mathbb Z$.
The computation uses the signed resolution cube with the multiplication and
comultiplication of $\mathbb Z[X]/(X^2)$.

The braid has writhe $w=7$. With the grading conversion in Remark 2.1,
$i=w-2I$ and $j=3w-2J$, the first nonzero framed row is $j=-13$.
Its singleton lies in degree $-5$, and its rank-two group lies in degree
$-3$. The ordered summands in Corollary 1.6 put the singleton in the
greater of the two distinct framed degrees. The displayed four-strand
presentation supplies the braid index upper bound in §9.1.

The signed word was selected using the LinkInfo entry `L11n294{0,0}`
in `database-knotinfo` version 2026.11.2. The homology computation uses the
word itself. The periodic closure of its resolution slices gives the circles,
and integral elementary row and column operations certify the relevant
differential images. An independent crossing-port construction gives the
same result. The bounded citing-literature comparison found no explicit
settlement. The database supplies the braid and earlier tabulated group data.
Lipshitz and Sarkar include the link name `L11n294` in their earlier
Steenrod-square computations. Historical priority remains unverified.

- [ArXiv v1](https://arxiv.org/abs/2305.18648v1), pp. 3, 5, and 36–37.
- [Published version](https://doi.org/10.1007/s13398-024-01594-z), pp. 3, 4, and 32.
- [LinkInfo dataset distribution](https://pypi.org/project/database-knotinfo/2026.11.2/).
- [Lipshitz–Sarkar, arXiv:1204.5776v3](https://arxiv.org/abs/1204.5776v3), Table 1, p. 43.


## Split decomposition for the bipartite circle-graph conjecture

The conjecture that independence complexes of all circle graphs
are wedges of spheres appears as Conjecture 1.3. Bakshi et al.
clarify that each connected component is allowed to be a wedge.
Bolognini and Sentinelli refute even this componentwise statement
in §5.3 using a torus, and give integral torsion in Example 6.2.
Their Conjecture 5.8 retains the bipartite question. The earlier
announcement of that bipartite result was withdrawn.
[Componentwise convention](https://arxiv.org/html/2412.01125)
[Torus and bipartite conjecture](https://arxiv.org/html/2611.40239v1#S5.SS3)
[Withdrawn preprint](https://arxiv.org/abs/2302.02527v3)

A minimum-order counterexample in a hereditary graph class is
connected and split-prime. For a split with cross edges
$A_0\times B_0$, write $X,Y$ for the independence complexes
on its two sides and $X',Y'$ for the complexes after deleting
$A_0,B_0$. The split complex is $(X'*Y)\cup(X*Y')$.
The two mapping cones of the inclusions $X'\subseteq X$ and
$Y'\subseteq Y$ come from adding one marker vertex on each side.
Each is an independence complex of a smaller induced graph.

When both smaller complexes have vertices, collapsing the two
basepoint cones presents the split union as a suspension. The
quotient of the full smash by the corresponding union of smashes
is $(X/X')\wedge(Y/Y')$. Its cofiber sequence gives free homology
when the six smaller complexes are componentwise wedges. The
two inclusion maps and the cofiber connecting map supply
spherical generators. Products of components away from both
quotient basepoints contribute classes in the image of the full
smash, so they do not contribute to the connecting map.
The resulting suspension is a wedge of spheres. The proof also
treats empty deletion complexes and gives the sphere ranks.
[Split theorem and full proof](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7307537837)

When the neighbors of each vertex in one color class are intervals
in a fixed linear order of the other class, the independence
complex is contractible or a single sphere. It is the suspension
of the union of the simplices on the complements of those intervals.
After removing redundant intervals, the leftmost interval gives
one simplex and the others form a cone. Their intersection gives
the same problem on a shorter ordered ground set.
[Interval recursion](https://github.com/the-omega-institute/trureturing-requests/issues/1105#issuecomment-7307789977)
