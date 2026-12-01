---
slug: shlyk-type21-clean-reduction
bibkey: shlyk2026partitionconvexity
doi: null
url: https://arxiv.org/html/2611.24835v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/ShlykConvexityIndex.shlyk_eventual_convexity_index
---

# A counterexample to universal one-step clean reduction for type $t_{21}$

## Problem

Write a partition of $n>0$ as a nonnegative integer vector
$p=(p_1,\ldots,p_n)$ with $\sum_{s=1}^n sp_s=n$. Its convexity index,
when it has a convex representation by other partitions of $n$, is the
least number of distinct others in such a representation with positive
real weights. A type $t_{21}$ representation has five summands with
weights $(7,5,4,4,1)/21$ up to permutation. At index five the summands
are affinely independent. An affine dependence would let one vary the
positive coefficients until at least one vanishes while preserving the
represented point and the coefficient sum.

Let $x$ have index five and be the unique strictly interior lattice point
of a type $t_{21}$ simplex $S=\operatorname{conv}(v_1,\ldots,v_5)$.
Must some lattice point on the relative boundary of $S$ other than its
vertices replace one $v_i$ so that the resulting four-simplex has exactly
its five vertices and $x$ as lattice points, with $x$ strictly interior?
All interiors and boundaries are taken relative to the affine span.
The universal assertion for a specified input simplex is false, even
with the stated uniqueness of its interior lattice point.
[#36782](https://github.com/the-omega-institute/trureturing/issues/36782)

## Motivation

In §3.4 of *On the Vertex Growth Rate of Integer Partition Polytopes and
Their Non-Vertex Structure* (arXiv:2611.24835v1), Vladimir A. Shlyk calls
the output a one-point clean lattice simplex. It has five boundary
lattice points (its vertices) and one interior lattice point (the
represented partition). He describes replacing a vertex with an extra
boundary lattice point and writes, “For type $t_{21}$, this reduction
property remains unproven.”
[Shlyk, §3.4](https://arxiv.org/html/2611.24835v1#S3.SS4)

Shlyk lists type $t_{21}$ for the partition $100=7+17+20+25+31$, and
Table A.3 lists $t_6$ among its clean types. The reconstructed
$t_{21}$ simplex below meets the two uniqueness hypotheses of the
positive case. It has one extra boundary point and one interior
lattice point, so the forced replacement connects the two types.
[Shlyk, §3.4](https://arxiv.org/html/2611.24835v1#S3.SS4) ·
[Table A.3](https://arxiv.org/html/2611.24835v1#A1.T3)

## Gap

The paragraph introduces non-clean configurations with one or more
extra boundary points. For $t_{21}$, it describes a boundary point at
the barycenter of a 3-face and leaves the input quantifiers, boundary
cardinality and interior uniqueness implicit. The universal statement
above fixes the input simplex, assumes a unique interior lattice
point and allows multiple extra boundary points. Its restriction to
exactly one extra boundary point has the positive answer below.
[Shlyk, §3.4](https://arxiv.org/html/2611.24835v1#S3.SS4)

The phrase “at the barycenter of a 3-face” also affects the scope.
In the reconstructed $n=100$ simplex the extra point has facet weights
$(3,1,1,2)/7$. The arithmetic centroid of that facet is
$(5/2,5/4,3/2,5/4,0)$ in the displayed multiplicity order. The
counterexample below addresses the coefficient type and permits any
extra boundary point. A literal lattice facet centroid would force a
second interior lattice point in a type $t_{21}$ simplex. The
literal-centroid reading with additional interior lattice points
allowed falls outside the verified assertion.

## Route

### The forced boundary point and the one-point boundary case

Order the vertices so that $21x=7v_1+5v_2+4v_3+4v_4+v_5$. Then
$$
q=6x-2v_1-v_2-v_3-v_4,\qquad
7q=3v_2+v_3+v_4+2v_5.
$$
The first expression makes $q$ integral. The second makes it nonnegative
and of weight $n$, and places it in the relative interior of the facet
opposite $v_1$. Its positive $v_5$ coordinate makes
$S_q=\operatorname{conv}(v_1,v_2,v_3,v_4,q)$ four-dimensional. The
identity $6x=2v_1+v_2+v_3+v_4+q$ puts $x$ in its strict relative
interior with type $t_6$. The old vertex $v_5$ is outside $S_q$, since
the $v_5$ barycentric coordinate on $S_q$ is at most $2/7$.
The same coordinate gives the volume ratio $2/7$, by multilinearity
of the determinant with the other four vertices fixed.
If the lattice points of $S$ are exactly the five vertices, $x$ and
$q$, containment $S_q\subset S$ proves that $S_q$ is clean.

### Testing a replacement

Write the old barycentric coordinates of $z$ and $y$ as $b$ and $a$.
Replacing $v_j$ by $z$ gives a four-simplex precisely when $b_j>0$.
In that case the new coefficients of $y$ are $a_j/b_j$ at $z$ and
$a_i-b_i a_j/b_j$ at each retained $v_i$. This follows by substituting
$z=\sum_i b_i v_i$ in the new representation, then equating the old
coefficients. Membership requires all new coefficients to be
nonnegative. Strict interior requires all of them to be positive.
For an interior $x$ with old coefficients $\alpha_i$, the admissible
deletion is the index attaining the strict minimum of
$\alpha_i/b_i$ over $b_i>0$. At exact index five, a tie for that
minimum would give a representation by at most four other partitions,
by taking a minimizing index and dropping the zero coefficients.
Thus each extra boundary partition has exactly one deletion that keeps
$x$ strictly interior.

### The full eight-part fiber

Use $n=45177903802221246$ and the following ordered part sizes.

| Multiplicity | Part size |
| --- | ---: |
| $a$ | 42181175637346 |
| $b$ | 42181180227652 |
| $c$ | 42191017253410 |
| $d$ | 21090587817602 |
| $t$ | 2151328752486726 |
| $u$ | 1328707032643872 |
| $v$ | 1328707321833150 |
| $s$ | 443109018151968 |

Set $B=2143$ and let $r_i$ denote the left side of row $i$.

| Row | Left side $r_i$ | Target |
| --- | --- | ---: |
| $0$ | $a+b+c+d+3t$ | 63 |
| $1$ | $a+42t+63u$ | 882 |
| $2$ | $b+48t+63v$ | 1008 |
| $3$ | $c+9t+21s$ | 189 |

Encode the rows by
$$
\operatorname{enc}(r)=\sum_{i=0}^3 B^i r_i+B^4\sum_{i=0}^3 r_i.
$$
The part size of each variable is the encoding of its column of coefficients.
The listed sizes are positive, distinct and at most $n$. The encoded
target is $\operatorname{enc}(63,882,1008,189)=n$, and its leading digit is $2142$.
For any supported partition of $n$, linearity gives $\operatorname{enc}(r)=n$. The
row values are nonnegative, so
$B^4\sum_i r_i\le n<B^5$. It follows that $\sum_i r_i<B$
and each $r_i<B$. Uniqueness of the base-$B$ digits now recovers the
four rows. Conversely the four rows imply the partition equation by
encoding both sides.

The projection $y=(a,b,c,d,3t)$ has sum $63$. It has an affine
inverse on the row solution space, obtained by taking $t=y_5/3$
and solving the last three rows for $u,v,s$. The five lifts of
the coordinate vertices $63e_i$ in the table below are nonnegative.
Their affine independence follows by projection, and their convex hull
is the affine inverse image of the nonnegative coordinate simplex
$\sum_i y_i=63$. Consequently each $y_i/63$ is a barycentric
coordinate, and the inverse is nonnegative on that simplex.

For integrality, $0\le t\le21$ and the last three rows require
$a\equiv21t\pmod{63}$, $b\equiv15t\pmod{63}$ and
$c\equiv12t\pmod{21}$. At $t=0$, $a,b$ are multiples of $63$
and $c$ is a multiple of $21$, giving $v_1,v_2,v_3,v_4,E,F$ from
the first row. At $t=21$, the first row forces $a=b=c=d=0$, giving
$v_5$. For $1\le t\le20$, let $a_0,b_0,c_0$ be the least
nonnegative residues of $21t,15t,12t$ modulo $63,63,21$ respectively.
Since $a,b<63$, the only choices are $a=a_0$, $b=b_0$,
$c=c_0+21j$ with integer $j\ge0$, and
$d=R(t)-21j$, where $R(t)=63-a_0-b_0-c_0-3t$. The values of $R(t)$,
in order, are
$$
(12,-18,-6,-36,-24,9,-21,-72,24,-27,
 -57,-45,-12,-42,-30,-60,-48,-15,-66,-96).
$$
Thus $(t,j)$ can only be $(1,0),(6,0),(9,0),(9,1)$. Solving for
the last three multiplicities gives the corresponding rows $x,q,P,P'$.
All lifts in the table satisfy the four equations and are nonnegative,
which proves both directions of the enumeration.

| Point | Multiplicities $(a,b,c,d,t,u,v,s)$ | Barycentric numerator $y$ over 63 |
| --- | --- | --- |
| $v_1$ | $(63,0,0,0,0,13,16,9)$ | $(63,0,0,0,0)$ |
| $v_2$ | $(0,63,0,0,0,14,15,9)$ | $(0,63,0,0,0)$ |
| $v_3$ | $(0,0,63,0,0,14,16,6)$ | $(0,0,63,0,0)$ |
| $v_4$ | $(0,0,0,63,0,14,16,9)$ | $(0,0,0,63,0)$ |
| $v_5$ | $(0,0,0,0,21,0,0,0)$ | $(0,0,0,0,63)$ |
| $E$ | $(0,0,21,42,0,14,16,8)$ | $(0,0,21,42,0)$ |
| $F$ | $(0,0,42,21,0,14,16,7)$ | $(0,0,42,21,0)$ |
| $P$ | $(0,9,3,24,9,8,9,5)$ | $(0,9,3,24,27)$ |
| $P'$ | $(0,9,24,3,9,8,9,4)$ | $(0,9,24,3,27)$ |
| $q$ | $(0,27,9,9,6,10,11,6)$ | $(0,27,9,9,18)$ |
| $x$ | $(21,15,12,12,1,13,15,8)$ | $(21,15,12,12,3)$ |

Outside the eight sizes, every multiplicity of $x$ is zero. In a
positive convex representation of $x$, nonnegativity forces each
summand to vanish at those same coordinates. Also, every lattice point
of $S$ or one of its replacement simplices has nonnegative integral
multiplicities, vanishes off the eight sizes, and has weight $n$ by
linearity. Hence the table exhausts both the partitions that can
represent $x$ and the lattice points of $S$. Only $x$ has all five
barycentric numerators positive.

### Exact convexity index

The original vertices give a type $t_{21}$ representation of $x$.
For the lower bound, consider any representation excluding $x$ and
project to the numerator coordinates. The first coordinate forces
$v_1$. Among the remaining options other than $v_2$, the second
coordinate is at most $3/2$ times the fifth. The target values $15$
and $3$ force $v_2$ as well.

At least one of $v_5,P,P',q$ must supply the fifth coordinate.
Each of these four has its third and fourth coordinates at most its
fifth coordinate. Together they therefore contribute at most $3$ in
each of coordinates three and four. The contributions still required
in those two coordinates are both in $[9,12]$. They must be supplied
by $v_3,v_4,E,F$. A positive multiple of one point from this group
either gives a zero coordinate or has ratio $1/2$ or $2$ between the
two coordinates. With both contributions in $[9,12]$, the ratio
belongs to $[3/4,4/3]$. Thus the group requires at least two
summands. The two forced vertices, at least one summand supplying the
fifth coordinate, and at least two supplying the residual give a
lower bound of five for arbitrary positive real weights.

## Falsifier

For $x$ in the eight-part example, take the ratios $y_j(x)/y_j(z)$
over the positive coordinates of each possible inserted point $z$.
The five nonvertex boundary lattice points and the five choices of
removed vertex give 25 possible updates. Exactly five yield a
four-simplex with $x$ still strictly interior. The minima and the
remaining lattice points follow from the displayed numerators and the
replacement formula. The last column excludes the new vertices and $x$.

| Insert $z$ | Delete | Strict minimum | Other lattice points retained |
| --- | --- | ---: | --- |
| $E$ | $v_4$ | $2/7$ | $F,P',q$ |
| $F$ | $v_3$ | $2/7$ | $E,P,q$ |
| $P$ | $v_5$ | $1/9$ | $E,F$ |
| $P'$ | $v_5$ | $1/9$ | $E,F$ |
| $q$ | $v_5$ | $1/6$ | $E,F$ |

For instance $F=(v_3+E)/2$ survives the insertion of $E$, and
$E=(v_4+F)/2$ survives the insertion of $F$. Each of the last
three replacements retains the whole edge $[v_3,v_4]$, including
$E$ and $F$. Thus every admissible one-step replacement has a
nonvertex boundary partition.

## Evidence

The formal endpoint for the counterexample is
`D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.result`,
the negation of `OneStepReduction.claim`. Its partition coordinates,
eight part sizes, total, vertex order and interior uniqueness
hypothesis coincide with those above. Direct scoped Lean compilation
and an import check succeeded, with axiom closure
`propext`, `Classical.choice` and `Quot.sound`. For the
$n=100$ calculation, finite Lean checks also verified the enumerated
fiber, the barycentric table and membership counts, and the separating
functionals without axioms.

### The original partition of 100

Use the order $(7,17,20,25,31)$, with $x=(1,1,1,1,1)$.
Enumerate the full supported fiber by choosing
$0\le e\le\lfloor100/31\rfloor$, then
$0\le d\le\lfloor(100-31e)/25\rfloor$, then
$0\le c\le\lfloor(100-31e-25d)/20\rfloor$ and
$0\le b\le\lfloor(100-31e-25d-20c)/17\rfloor$. Retain a choice
when $100-31e-25d-20c-17b$ is divisible by $7$ and set $a$ equal
to that quotient. This gives seven rows with $e=0$, three with
$e=1$, one with $e=2$ and one with $e=3$. The table gives all
twelve, together with the old barycentric coordinates for the ordered
simplex $(v_1,v_2,v_3,v_4,v_5)$ in this example.

| Point | Multiplicities $(a,b,c,d,e)$ | Barycentric numerators over 2100 |
| --- | --- | --- |
| $v_4$ | $(0,0,0,4,0)$ | $(0,0,0,2100,0)$ |
| $v_3$ | $(0,0,5,0,0)$ | $(0,0,2100,0,0)$ |
| $v_1$ | $(1,0,0,0,3)$ | $(2100,0,0,0,0)$ |
| $x$ | $(1,1,1,1,1)$ | $(700,500,400,400,100)$ |
| $v_2$ | $(1,4,0,1,0)$ | $(0,2100,0,0,0)$ |
| | $(3,1,0,0,2)$ | $(1400,400,-100,-100,500)$ |
| $q$ | $(3,2,1,1,0)$ | $(0,900,300,300,600)$ |
| | $(5,0,2,1,0)$ | $(0,-300,600,600,1200)$ |
| | $(5,2,0,0,1)$ | $(700,800,-200,-200,1000)$ |
| | $(7,0,1,0,1)$ | $(700,-400,100,100,1600)$ |
| | $(7,3,0,0,0)$ | $(0,1200,-300,-300,1500)$ |
| $v_5$ | $(9,1,1,0,0)$ | $(0,0,0,0,2100)$ |

The vertex matrix with the $v_i$ as columns has determinant $-2100$.
Each numerator vector in the table sums to $2100$ and multiplication
by the vertex matrix gives $2100$ times the listed multiplicity
vector. The signs therefore give the simplex membership test. Exactly
the five vertices, $x$ and $q$ are in the simplex. The formula for the
forced boundary point now gives the clean replacement $v_5\mapsto q$
with weights $(2,1,1,1,1)/6$. The minimum-ratio test makes this the
sole admissible one-step replacement.

The index lower bound can be checked by five linear functionals on the
twelve multiplicity vectors. For each row below, evaluate the functional
on the fiber with $x$ removed. The listed group is exactly the set
exceeding the bound. Since the value on $x$ also exceeds the bound,
every convex representation uses a member of that group.

| Functional | Bound | Value at $x$ | Forced group |
| --- | ---: | ---: | --- |
| $-3a-b-c+3d$ | $-3$ | $-2$ | $\{v_4\}$ |
| $-2a+2c-d$ | $-2$ | $-1$ | $\{v_3\}$ |
| $-3a-b-2c-3d$ | $-10$ | $-9$ | $\{v_1\}$ |
| $-3a+3b-c-d$ | $-3$ | $-2$ | $\{v_2\}$ |
| $4a+c+d$ | $5$ | $6$ | All seven other alternatives |

These groups are disjoint. Positivity forces any representation to
stay on the displayed support, so the lower bound applies to the full
partition polytope. The five-term representation in the table attains
the bound. Any five-term representation uses $v_1,v_2,v_3,v_4$ and
one other alternative $z$. Comparing the old $v_5$ coordinate shows
that the coefficient of $z$ is $100$ divided by its last barycentric
numerator in the table. The possible coefficients are
$1/5,1/6,1/12,1/10,1/16,1/15,1/21$. Only $1/21$ is a $t_{21}$
weight, which forces $z=v_5$. The reconstructed type $t_{21}$
simplex is therefore unique for this partition up to vertex order.

### Repeated replacements

In the counterexample, first replace $v_4$ by $E$. The point $F$ is
on the current edge $[v_3,E]$, so it can next replace $v_3$. The
resulting simplex $(v_1,v_2,F,E,v_5)$ still represents $x$ with
weights $(7,5,4,4,1)/21$, because $E+F=v_3+v_4$. Its sole
lattice point beyond the vertices and $x$ is $q$. Indeed
the previous step had $F,P',q$ as additional points. In the new
simplex nonzero contributions to coordinates three and four come
only from $E,F$, so their ratio must lie in $[1/2,2]$. This excludes
$P'$, with ratio $8$, and $q$ remains by the facet identity applied
to the new vertices. The last step replaces $v_5$ by $q$ and is
clean by the one-point boundary argument. This also exhibits a
different type $t_{21}$ simplex for the same center that admits a clean
one-step replacement.

More generally, with exact index five and a unique original strict
interior lattice point $x$, every extra lattice point in a nested
four-simplex containing $x$ strictly lies on its boundary. The
minimum-ratio rule gives a strict replacement at each such point,
and the removed vertex lies outside the new simplex by extremality
in the current simplex. Each step strictly reduces the finite
lattice-point set. This is the boundary case of the iterative
subdivision in the proof of Shlyk's earlier Theorem 3. That proof
also permits subdivision through an interior lattice point and only
then specializes to index three for the equal-coefficient conclusion.
[Shlyk, Theorem 3 and proof](https://arxiv.org/pdf/1805.07989v2#page=5)

## Triage

| Assertion | Result |
| --- | --- |
| Every specified type $t_{21}$ simplex of an index-five partition with a unique interior lattice point has a clean one-step boundary replacement | Refuted by the eight-part fiber above |
| The input has a unique interior lattice point and exactly one extra boundary point | The forced $q$ gives a clean replacement of type $t_6$ |
| Shlyk's displayed partition of $100$ | The reconstructed type $t_{21}$ simplex satisfies both uniqueness hypotheses and reduces to type $t_6$ in one step |
| Repeated boundary replacements under the unique-interior hypothesis | Finite descent gives a clean simplex |

## ASSUMED-UNVERIFIED

The intended scope of the prose in §3.4 beyond the displayed
configurations is unspecified. It remains open here whether every
index-five partition admitting a type $t_{21}$ simplex with unique
interior lattice point has *some* such simplex that reduces cleanly in
one step. The eight-part center itself has such a simplex.

The restricted positive result, the full geometric argument for $n=100$
and the repeated-replacement result have mathematical proofs above.
Their end-to-end Lean formalizations remain unverified. Global priority
and the completeness of the literature search remain unverified.
