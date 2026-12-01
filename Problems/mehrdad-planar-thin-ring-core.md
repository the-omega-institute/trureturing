---
slug: mehrdad-planar-thin-ring-core
bibkey: mehrdad2026minimum
doi: null
url: https://arxiv.org/html/2611.18633v1#S7.SS2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Lattices/FourGridCollinearTriples
---

# Mehrdad §7.2 — the sharp planar thin-ring count

## Problem

For an integer $n\ge1$, let $H_n$ be the Minkowski sum of the
segments $[0,m_d d]$ over one representative $d$ of each opposite
pair of primitive integer directions with $\|d\|_\infty\le n$, where
$m_d=\lfloor n/\|d\|_\infty\rfloor$. Let $P$ be the normalized hull
obtained by choosing $d=(a,b)$ with $a>0$ or $a=0<b$ and translating
both coordinate minima to zero. Reversing a representative translates
the unnormalized hull by a lattice vector. Put $B_j(p)=p+[-j,j]^2$
and $k=n+1$. Mehrdad asks whether the set

$$R_n=\{p\in P\cap\mathbb Z^2:B_k(p)\not\subseteq P\}$$

is always a core in the graph on $\mathbb Z^2$ with distinct vertices
adjacent at sup-norm distance at most $n$. In this finite ring, the
core criterion is nonemptiness and at least $q=2n^2+2n+1$ points of
$R_n$ in $B_n(p)$ for every $p\in R_n$, counting $p$ itself. The
corresponding minimum number of adjacent ring vertices is $q-1$.
Lean proves the closed-count bound for every $n\ge1$ and proves
that every lattice vertex of $P$ belongs to $R_n$ and attains equality.
[Mehrdad, Definition 1.1 and equations (2)–(3)](https://arxiv.org/html/2611.18633v1#S1) ·
[§7.2](https://arxiv.org/html/2611.18633v1#S7.SS2) ·
[Issue #36932](https://github.com/the-omega-institute/trureturing/issues/36932)

## Motivation

The frozen four-point grid result counts collinear subsets using
coordinatewise conditions on their endpoints. Here a different
integer-grid count reduces to inclusive intervals on horizontal rows.
The required estimate concerns the smallest neighborhood count over
all centers of a specified shell.
[FourGridCollinearTriples.lean](../D5/S3/Arith/Lattices/FourGridCollinearTriples.lean)

## Gap

§7.2 reports exact tests through $n=10$ and poses the question for all
positive radii. Theorem 5.6 gives the planar construction with erosion
radius $2n$. Corollary 5.3 gives the majority bound in the full hull,
so applying it to the thin ring requires controlling the neighbors lost
to the erosion. The published radius-$11$ count is 54,864 ring sites
with minimum closed count 265. The public solution on #36932 gives
the all-radius mathematical proof formalized here. Publication priority
beyond this record is unverified.
[Literature note](../Library/FiniteGeometry/mehrdad2026minimum.md) ·
[Theorem 5.6](https://arxiv.org/html/2611.18633v1#S5.Thmtheorem6) ·
[Radius-$11$ count](https://github.com/the-omega-institute/trureturing/issues/36932#issuecomment-7296702349) ·
[Earlier public proof](https://github.com/the-omega-institute/trureturing/issues/36932#issuecomment-7296867343)

## Route

### Exact hull and erosion criteria

For $d=(a,b)$ the outward facet normals are $(-b,a)$ and $(b,-a)$.
Indeed, the exposed face of the sum is the sum of exposed faces of
the segments. A nonzero normal perpendicular to a generator exposes
that segment and endpoints of all other segments. Every other
normal exposes a point. The resulting facet halfplanes define $P$.
Before translation their supports are
$c_u=\sum_d m_d\max(0,u\cdot d)$. Translate the coordinate minima
to zero by subtracting the vector $o$ with coordinates
$o_i=\sum_d m_d\min(0,d_i)$, and subtract $u\cdot o$ from each $c_u$.
All subsequent coordinates and supports refer to this normalization.

For any integer $j\ge0$, $B_j(p)\subseteq P$ holds exactly when
$u\cdot p\le c_u-j\|u\|_1$ for every facet normal $u$, because
the maximum of $u\cdot v$ on $[-j,j]^2$ is $j\|u\|_1$. Use $j=0$
for hull membership and $j=k$ for erosion membership. Equality
belongs to the erosion. On an integer row $y$ set
$r=c_u-j\|u\|_1-u_y y$. Intersect the upper bounds
$x\le\lfloor r/u_x\rfloor$ for $u_x>0$ and lower bounds
$x\ge-\lfloor r/(-u_x)\rfloor$ for $u_x<0$. If $u_x=0$, require
$r\ge0$. A failed row constraint or reversed bounds gives an empty
interval. Subtracting the erosion interval from the hull interval
gives the ring row.

### Geometry for $n\ge7$

The centered generating segments are invariant as a family under
coordinate sign changes and interchange. Thus $P$, the lattice
windows, and $R_n$ have the symmetries $x\mapsto W-x$,
$y\mapsto W-y$, and $(x,y)\mapsto(y,x)$, where
$W=\sum_d m_d|d_x|$ is the common width. Every orbit meets the sector
$x\le y\le W/2$. Convexity and reflection give the integer hull row
$[L(s),W-L(s)]$, where $L(s)$ is the ceiling of the real left
endpoint. The real left boundary is convex as a function of height,
so its upward edges have increasing horizontal-to-vertical slopes.
In particular $L$ is symmetric about $W/2$ and nonincreasing up
to it.

Write the southwest facet as $x+y=h$. Its endpoints are
$V_0=(D,D-n)$ and $V=(D-n,D)$, since its primitive direction
$(-1,1)$ has multiplicity $n$ and interchange swaps the endpoints.
Thus $h=2D-n$. Put $Y=\lceil h/2\rceil=D-\lfloor n/2\rfloor$ and
$f=h-Y=D-\lceil n/2\rceil$. The sector condition and $x+y\ge h$
imply $y\ge Y$.

The first two edges below $V_0$, in descending order, have upward
vectors $(-n,n-1)$ and $(-(n-1),n-2)$ and multiplicity one.
For a steeper negative slope $-p/b$, its excess in absolute value
over $1$ is $(p-b)/b$. The smallest two positive excesses have
$p-b=1$ and $b=n-1,n-2$, since $p-b\ge2$ implies
$(p-b)/b\ge2/(n-2)$. Descending either edge increases the real
left endpoint's excess over $h-s$ by one over the height of the
edge. Taking ceilings gives

$$
\begin{aligned}
L(s)&=h-s+1 &&(D-2n+1\le s<D-n),\\
L(D-n)&=D,\\
L(s)&\le h-s+2 &&(D-3n+3\le s\le D-n).
\end{aligned}
$$

Here $D-3n+3\ge0$ is the bottom height of the two-edge chain.
Above $V_0$ the slopes through the midline are at least $-1$,
and taking ceilings at integer heights preserves the resulting
difference bound. Below $V_0$ use the first-edge formula, and for
rows straddling $V_0$ use also $L(t)\ge h-t$. Together these give

$$L(s)-L(t)\le t-s+1\qquad(D-2n+1\le s\le t\le W/2). \tag{1}$$

For $n\ge4$, the left chain above $V$ and below the vertical side
includes the four distinct primitive edges $(-1,n)$,
$(-(n-1),n)$, $(-1,n-1)$, and $(-(n-2),n-1)$. Their slopes are
strictly between $-1$ and $0$ and their multiplicities are one.
Adding their rises and half of the vertical side gives

$$W/2-D\ge 2n+2(n-1)+n/2=(9n-4)/2. \tag{2}$$

Fix an integer row $Y\le y\le W/2$ and a neighboring row $y'$
with $|y'-y|\le n$. Set $z'=\min(y',W-y')$. Then
$y-n\le z'\le y+n$ and $z'\le W/2$. For $n\ge7$,
$Y-n-k\ge D-3n+3$ and $D-2n+1\le Y-k<D-n$. Also
$W/2+n+k\le W$ by (2). Thus the relevant corner rows are in the
hull's height range. A square is in $P$ exactly when its four
corners are in $P$. Of the two corner rows, $z'-k$ is the lower
height after reflecting into the lower half. Monotonicity gives
the candidate left erosion bound $C(y')=L(z'-k)+k$, with right
bound $W-C(y')$. The two-edge bound and the first-edge formula yield

$$
C(y')\le L(Y-n-k)+k\le f+3n+4,\qquad
C(y)\le L(Y-k)+k\le f+2n+3 .
$$

Since $f\le D-n/2$, (2) gives $2(f+3n+4)\le W$. The erosion
interval is therefore nonempty on each neighboring row. Its left
ring interval is $[L(y'),C(y')-1]$, nonempty because
$C(y')\ge L(y')+k$, and its right ring interval starts at
$W-C(y')+1$.

### Minimize on the full row before restricting to the sector

Put $A=L(y)$ and $B=C(y)-1$. For **every** integer $x\in[A,B]$,
including $x>y$, the right ring interval of every neighboring row
misses the window because

$$x+n+C(y')\le2f+6n+6\le2D+5n+6\le W.$$

For a neighboring row put $l=L(y')$ and $r=C(y')-1$. Since
$y-n\ge Y-k+1\ge D-2n+1$, (1) gives $l\le L(y-n)\le A+n+1$.
If $z'\le y$, monotonicity gives
$C(y)\le C(y')$. Otherwise (1) applied to $y-k$ and $z'-k$
gives $C(y)-C(y')\le z'-y+1\le n+1$. In either case
$r+n\ge B-1$. Thus each of the four entries below is nonnegative
on $[A,B]$, and the exact inclusive overlap length is

$$
\begin{aligned}
&\max(0,\min(r,x+n)-\max(l,x-n)+1)\\
&\qquad=\min(2n+1,r-l+1,x+n-l+1,r-x+n+1).
\end{aligned}
$$

The minimum of these affine functions of real $x$ is concave.
Summing over neighboring rows gives a concave extension of the
count at every integer in $[A,B]$. Its minimum over those integers
is the smaller of the counts at $A$ and $B$. Reflection gives the
same minimum on the full ring row. The actual sector in that row
has left interval $[A,\min(B,y)]$ when nonempty and contains no point
of the right interval. The full-row estimate bounds this truncated
interval even when $B$ lies beyond the diagonal.

### Bound the two endpoint counts and attain equality

At $p=(A,y)$ choose a support facet through the real left endpoint
on row $y$ with $u_x<0$. Such a facet defines a lower bound active
at that endpoint, including when it is a vertex. Rounding up to
$A$ leaves slack $s=c_u-u\cdot p<|u_x|\le\|u\|_1$. Every hull
lattice point in $B_n(p)$ has slack at most
$s+n\|u\|_1<k\|u\|_1$, so all those points remain in the ring.
Theorem 5.2 represents $p$ (up to normalization) by integral
coefficients $0\le t_d\le m_d$. Varying one coefficient at a
time gives $m_d$ distinct neighbors along $d$ within radius $n$.
The nonzero ball vectors split into opposite pairs of multiples
of these primitive directions, so $\sum_d m_d=q-1$. Including
$p$ gives the bound $q$. [Theorem 5.2](https://arxiv.org/html/2611.18633v1#S5.Thmtheorem2) ·
[Corollary 5.3](https://arxiv.org/html/2611.18633v1#S5.Thmtheorem3)

At $p=(B,y)$ the full radius-$n$ lattice window lies in the hull.
Its left edge satisfies $B-n=L(y-k)\ge L(y-n)\ge L(y')$
throughout the window, and its right edge satisfies
$B+n\le W-C(y')\le W-L(y')$. Since $B=C(y)-1$, some facet
has slack $s<k\|u\|_1$ at $p$. Every displacement $v$ in the
window with $u\cdot v\ge0$ preserves this strict upper bound
on slack and leaves $p+v$ in the ring. Opposite pairs together
with the zero displacement furnish at least $q$ such points.
Both endpoint bounds and the sector symmetry now give the
majority bound everywhere for $n\ge7$.

The mathematical proof gives equality along the full lattice boundary.
For every radius, any lattice point on a support facet has zero
slack there, so all its hull neighbors within radius $n$ stay in
the ring. Lemma 3.5 gives exactly $q$ such points. In its count,
all strictly inward displacements are permitted by moving one
generator coefficient from its exposed endpoint, and all outward
ones leave the hull. If the facet length in primitive steps is $m_d$,
exactly $m_d+1$ of the $2m_d+1$ tangent displacements stay on the
facet, including the center. The count is
$((2n+1)^2-(2m_d+1))/2+(m_d+1)=q$. Every vertex is a lattice
point, which also proves that $R_n$ is nonempty.
[Lemma 3.5](https://arxiv.org/html/2611.18633v1#S3.Thmtheorem5)

## Falsifier

A counterexample would be an integer $n\ge1$ and a lattice center
passing the hull test and strictly violating a radius-$(n+1)$
erosion inequality, with at most $2n^2+2n$ ring points in its
closed radius-$n$ square.

## Evidence

### Lean statements and scope

The kernel-checked `MehrdadAllRadii.thin_ring_lower` proves
$q\le |R_n\cap B_n(p)|$ for every natural $n\ge1$ and each
$p\in R_n$. The theorem `MehrdadAllRadii.thin_ring_minimum` also
provides a lattice extreme point of the real hull in $R_n$ whose
closed count equals $q$. The vertex theorems give membership and
equality at every lattice extreme point. Equality for lattice points in
edge interiors follows from the support argument and Mehrdad’s
Lemma 3.5 above.
[Minimum.lean](../D5/S3/Geometry/Polygons/ThinRings/Minimum.lean) ·
[VertexCounts.lean](../D5/S3/Geometry/Polygons/ThinRings/VertexCounts.lean) ·
[Blueprint](../Blueprint/D5/S3/Geometry/Polygons/ThinRings/Minimum.md)

Lean tests erosion on the integer box. Its four corners are lattice
points and their convex hull is the real square, so this test agrees
with the source definition for the convex hull $P$. For $1\le n\le6$
the proof matches the hull to its exact halfplanes and transfers the
certified row counts. For $n\ge7$ the hull symmetries and horizontal
slice argument reduce the bound to endpoint counts. The proof constructs
integral generator representations for the rounded left endpoints used
in this argument. Mehrdad's full-hull integral representation theorem
has broader scope.
[Ring definition](../D5/S3/Geometry/Polygons/MehrdadThinRing.lean) ·
[SmallRadii.lean](../D5/S3/Geometry/Polygons/ThinRings/SmallRadii.lean) ·
[LeftEndpoints.lean](../D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.lean)

### Exact finite branch for $1\le n\le6$

For each radius generate representatives $(a,b)$ from
$-n\le a,b\le n$ with $a>0$ or $a=0<b$ and
$\gcd(|a|,|b|)=1$. Compute the facet supports and normalized
width as above. For each $y=0,\ldots,W$, use the hull and
erosion criteria to form the integer ring intervals. For each
center $x$ in those intervals sum
$\max(0,\min(r,x+n)-\max(l,x-n)+1)$ over every ring interval
$[l,r]$ in the rows $y-n,\ldots,y+n$, with rows outside
$[0,W]$ empty. Taking the minimum of these integer sums gives
the following exhaustive values.

| $n$ | $W$ | $\lvert R_n\rvert$ | Minimum closed count |
|---:|---:|---:|---:|
| 1 | 3 | 12 | 5 |
| 2 | 12 | 108 | 13 |
| 3 | 33 | 464 | 25 |
| 4 | 66 | 1,220 | 41 |
| 5 | 129 | 2,952 | 61 |
| 6 | 192 | 5,180 | 85 |

### A strictly interior example

The following mathematical examples supplement the vertex statement.
For $n\ge4$, the point $(D,D+n+2)$ in normalized coordinates is
strictly interior to $P$ and has ring count $q+1$. Relative to
$V=(D-n,D)$, its radius-$n$ window is $[0,2n]\times[2,2n+2]$.
All its rows are between heights $D$ and $W/2$ by (2), with
left bound at most $D-n$ and right bound at least $W-D+n$,
so the window lies in $P$. The corner rows for testing erosion
range from $D+1-n$ to $D+3n+3\le W/2$. On them the largest
left bound is $D-1$ and the smallest right bound is $W-D+1$,
which is at least the furthest right tested coordinate $D+2n+1$.
Monotonicity then makes the lower-left corner the sole remaining
test.

Relative to $V$, these lower-left corners run over
$[-n-1,n-1]\times[1-n,n+1]$. Their row left bounds are $-t$
for $1-n\le t\le0$ on the diagonal and $1-t$ for $1\le t\le n$
on the edge $(-(n-1),n)$. This is the next edge above $V$ because
its slope exceeds $-1$ by the least possible amount $1/n$.
The next unit of height has slope in $(-1,0]$, giving the integer
bound $1-n$ at $t=n+1$. The number of corners strictly to the left
is $\sum_{t=1-n}^0(n+1-t)+\sum_{t=1}^n(n+2-t)+2=q+1$.
The center itself has corner $(-1,1)$, strictly left of the row
bound at $t=1$. Its height and horizontal coordinate lie strictly
between the corresponding hull bounds. At $n=3$, direct enumeration
gives the strictly interior center $(7,12)$ with count $26=q+1$.

## Triage

Theorem. The conclusion concerns the local majority condition and
the minimum closed-neighborhood count in this specified planar ring.
For comparison, the radius-two ring has 108 sites and the paper's
minimum planar core has 96. [Mehrdad, §4](https://arxiv.org/html/2611.18633v1#S4)

## ASSUMED-UNVERIFIED

The scoped Lean replay checks the normalized hull and ring on the
pinned Mathlib backend. Its axiom readout lists `propext`,
`Classical.choice`, and `Quot.sound`. A Lean equivalence for changing
primitive representatives or for an independently presented translate
is outside that replay, as are the edge-interior and strictly interior
count statements above.

First-freeze admission remains pending. The endpoint module has no
state entry in `Golden/Frozen/state/`. Scoped Scribe verification
covers 705 exact theorem displays, with 703 uniquely bound declaration
handles. The two compiler-generated `Halfplane` constructor theorems
have formula displays under their qualified names. Direct Reg validation
covers nine new registrations and four reused registrations, each with
an open continuation. Repository admission and required dev CI remain
unverified for this candidate.
