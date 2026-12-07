---
slug: cantone-2021-affine-shrinkability
bibkey: cantone2021resolutions
doi: 10.37236/10328
url: https://arxiv.org/pdf/2103.01581v1
triage: theorem
motivation_gids:
  - D5/S3/QuantumBounds/FacetRigidityBridge.rigidity_facet_bridge
---

# Shrinkable subsets of finite affine convex geometries

## Problem

“Given an affine convex geometry $(Z,\mathcal G)$, characterize when a subset of $Z$ is shrinkable.” This is Problem 4.7 in arXiv v1 and Problem 47 in the journal. Let $Z$ be a finite nonempty set of distinct points of a real affine space. The closure is $\operatorname{cl}_Z(A)=Z\cap\operatorname{conv}(A)$, where $\operatorname{conv}(\varnothing)=\varnothing$. A subset $S\subseteq Z$ is shrinkable if it occurs as a fibre of size at least two in a resolution of this geometry with at least two base points. Consequently $1<|S|<|Z|$. [arXiv v1, p. 20](https://arxiv.org/pdf/2103.01581v1#page=20) · [Journal, p. 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=26) · [#37147](https://github.com/the-omega-institute/trureturing/issues/37147)

## Motivation

Replacing an occupied fibre by a single point should preserve the closure relations seen by outside points. A geometric test identifies which minimal dependencies constrain that replacement and which face conditions constrain the fibre itself. The frozen facet theorem is related through its use of supporting functionals to localize convex combinations to a face.

## Gap

Theorem 3.11/29 gives the atomistic criterion (T1) and (T2). Proposition 4.9/49 translates (T1) into the proper-face test. The text after that proposition asks for the geometric translation of (T2). Proposition 4.11/51 already shows in its proof that any selection of representatives of a minimally supporting family of base points generates the root of a known affine resolution. The proof of Theorem 3.8/26 already constructs a resolution with the prescribed subset as its unique nontrivial fibre. The contribution below is the coordinate criterion, including the translated replacement cone, and the closure identities for that construction using any representative from the given point configuration. [arXiv v1, Theorem 3.8](https://arxiv.org/pdf/2103.01581v1#page=11) · [Journal, Theorem 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=13) · [arXiv v1, pp. 15, 21–23](https://arxiv.org/pdf/2103.01581v1#page=21) · [Journal, pp. 16, 26–29](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=26)

## Route

### Characterization

A **rooted simplex** is a pair $(r,C)$ with $r\in Z\setminus C$ and $C\subseteq Z$ inclusion-minimal subject to $r\in\operatorname{conv}(C)$. Every convex representation on $C$ has strictly positive weights, since a zero weight permits deletion. If the support were affinely dependent, a nonzero affine dependence would have weights summing to zero. Adding a positive multiple of this dependence, up to the first vanishing coefficient, would preserve the point and the sum of the coefficients and delete a support point. Thus $C$ is affinely independent. Conversely, positive barycentric coordinates on an affinely independent $C$ preclude every deletion by uniqueness. Equivalently $r$ is in the relative interior of the simplex with vertex set $C$. If $\delta=\dim\operatorname{aff}(Z)$, then $2\le |C|\le \delta+1$.

For $1<|S|<|Z|$, **$S$ is shrinkable if and only if both of the following tests hold.**

1. For each rooted simplex $(r,C)$ with $r\in S$, one has $C\subseteq S$.
2. For each rooted simplex $(r,C)$ with $r\notin S$ and $C\cap S\ne\varnothing$, one has $C\cap S=\{s\}$ for some $s$, and for every $t\in S$,
   $r\in\operatorname{conv}((C\setminus\{s\})\cup\{t\})$.

Equivalently, the first test requires that $S$ be the intersection of $Z$ with a union of proper faces of $\operatorname{conv}(Z)$. In the second, once the intersection is known to be a singleton, the replacement test is the coordinate condition

$$
S\subseteq r+\operatorname{cone}\{r-b:b\in C\setminus\{s\}\},
$$

where the cone consists of nonnegative linear combinations. All rooted simplices are taken in the given ground set, over all support sizes.

### Proof via the published extreme-point characterization

Put $E(A)=\{r\in A:r\notin\operatorname{conv}(A\setminus\{r\})\}$. The affine geometry is atomistic because its singletons are closed. In the eligible size range Theorem 3.11/29 says that shrinkability is equivalent to the following two conditions for all $A\subseteq Z$.

$$
\begin{aligned}
\mathrm{(T1)}\quad & E(A)\cap S\ne\varnothing \ \Longrightarrow\ E(A\cap S)\subseteq E(A),\\
\mathrm{(T2)}\quad & A\cap S\ne\varnothing \ \Longrightarrow\ E(A)\setminus S\subseteq E(A\cup S).
\end{aligned}
$$

The theorem's (T3) follows from (T1) in the atomistic case. Proposition 4.9/49 makes (T1) equivalent to the proper-face condition. If $r$ is in one such face, every vertex of any minimal convex support of $r$ is in that face. This follows by applying a supporting affine functional to the positive convex combination for $r$. Conversely, if test 1 holds and $r\in E(A\cap S)$ lies in $\operatorname{conv}(A\setminus\{r\})$, choose an inclusion-minimal support inside $A\setminus\{r\}$. Test 1 puts that support in $(A\cap S)\setminus\{r\}$, a contradiction. This actually gives the inclusion in (T1) for all $A$.

For (T2), write $O=Z\setminus S$. Its contrapositive for a fixed outside root gives the following hull condition:

$$
\begin{gathered}
r\in O,\quad B\subseteq O\setminus\{r\},\quad r\in\operatorname{conv}(B\cup S)\\
\Longrightarrow\quad r\in\operatorname{conv}(B\cup\{t\})\quad\text{for every }t\in S.
\end{gathered}
\tag{1}
$$

Indeed, in the forward direction apply (T2) to $A=B\cup\{r,t\}$. In the reverse direction, if $A$ meets $S$ and $r\in E(A)\setminus S$ loses extremeness on filling $S$, take $B=(A\setminus S)\setminus\{r\}$ and any $t\in A\cap S$. Equation (1) puts $r$ in $\operatorname{conv}(A\setminus\{r\})$, a contradiction.

Apply (1) to any rooted simplex rooted in $O$ that meets $S$, with $B=C\setminus S$. Taking $t\in C\cap S$ first, minimality forces $C=B\cup\{t\}$, so exactly one vertex is in $S$. Then (1) gives every replacement. Conversely, under the hypothesis of (1), take an inclusion-minimal support $C\subseteq B\cup S$ for $r$. If $C$ misses $S$, it is contained in $B$. Otherwise test 2 replaces its sole vertex in $S$ by the specified $t$. Both cases give (1).

Put $D=C\setminus\{s\}$ for such a simplex. Minimality gives $r\notin\operatorname{conv}(D)$. In a convex representation $r=\alpha t+\sum_{b\in D}\beta_b b$ with weights summing to one, $\alpha>0$. Hence $t-r=\sum_{b\in D}(\beta_b/\alpha)(r-b)$. Conversely, if $t-r=\sum_{b\in D}\gamma_b(r-b)$ with $\gamma_b\ge 0$, then

$$
r=\frac{t+\sum_{b\in D}\gamma_b b}{1+\sum_{b\in D}\gamma_b}.
$$

This proves the closed-cone formula. If the full test holds, every replacement support is itself minimal. A proper support inside $D\cup\{t\}$ must contain $t$ because $r\notin\operatorname{conv}(D)$. Test 2 on this smaller support would let us replace $t$ by $s$, contradicting minimality of $C$. Accordingly all weights in each successful replacement are positive. The vectors $r-b$ for $b\in D$ are linearly independent, since $D$ is affinely independent and $r\notin\operatorname{aff}(D)$ by its positive barycentric coordinate at $s$. Thus in the full test every replacement point is in the relative interior of the corresponding cone. The closed-cone formula also describes the individual test when its boundary is attained.

### Resolution and change of representative

Choose any $s_0\in S$ and use a disjoint labelled copy of $Y=O\cup\{s_0\}$ as the base. Place the geometry induced on $S$ over the label of $s_0$ and place singleton fibres over $O$. Test 1 gives $s_0\notin\operatorname{conv}(O)$, since a minimal support in $O$ would violate that test. Thus $s_0$ is extreme in every subset of $Y$ containing it. Write $P(A)=(A\cap O)\cup\{s_0\}$ if $A$ meets $S$ and $P(A)=A\cap O$ otherwise. Then for every $A\subseteq Z$,

$$
\begin{aligned}
\operatorname{cl}_Z(A)\cap S &= S\cap\operatorname{conv}(A\cap S),\\
\operatorname{cl}_Z(A)\cap O &= O\cap\operatorname{conv}(P(A)).
\end{aligned}
\tag{2}
$$

The first equality follows from test 1 on minimal supports for points absent from $A$, together with monotonicity. In the second equality, each point of $A\cap O$ belongs to both sides. For any other outside point, a minimal support on either side either lies in $A\cap O$ or uses one point of $S$. Test 2 replaces this point by $s_0$ from left to right, or by any point of $A\cap S$ from right to left. When $A\cap S=\varnothing$, $P(A)=A$ and the outside equality is immediate.

The resolution definition requires closed projection, closed intersections in occupied fibres, and full occupancy for fibres over non-extreme projected points. The third condition is automatic here by the extremeness of $s_0$ and the singleton sizes of other fibres. Since $s_0$ cannot enter the base closure unless it is already in $P(A)$, (2) says that the first two conditions hold exactly when $A$ is closed. This constructs a nontrivial resolution. Applied to subsets of different transversals, (2) also proves that the bijection fixing $O$ and sending one representative to another preserves closure. The fibres, projections and closure formulas are those of Definition 3.1/19, Remark 3.4/22 and Lemma 3.5/23. [arXiv v1, pp. 7–11](https://arxiv.org/pdf/2103.01581v1#page=7) · [Journal, pp. 8–11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=8)

Necessity also follows from a given resolution. Theorem 4.3/43 says its base point under $S$ is globally extreme. In the resolution closure formula, points in $S$ can therefore enter only through closure within $S$. Outside $S$, replacing one representative by another or filling an already occupied $S$ leaves the projection and all other fibre intersections fixed, so outside closure is invariant. Applied to minimal supports, these two facts give test 1 and (1). This argument applies even when the original resolution has other nonsingleton fibres. [arXiv v1, Lemma 3.5, p. 10](https://arxiv.org/pdf/2103.01581v1#page=10) · [arXiv v1, Theorem 4.3, p. 18](https://arxiv.org/pdf/2103.01581v1#page=18) · [Journal, Lemma 23, p. 11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=11) · [Journal, Theorem 43, p. 24](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=24)

## Falsifier

A fibre of an actual nontrivial resolution violating either test, or a proper subset of size at least two passing both tests whose constructed resolution gives a different family of closed sets, would falsify the theorem. A three-point segment together with an off-line point exhibits both a face obstruction and a valid fibre containing a nonvertex.

- In $Z=\{(-1,0),(0,0),(1,0),(0,1)\}$, the two extreme points $s=(-1,0)$ and $t=(0,1)$ each lie on singleton proper faces. For $r=(0,0)$ and $b=(1,0)$, $\{b,s\}$ supports $r$ and $\{b,t\}$ fails to do so. The face condition alone is insufficient.
- The whole three-point segment in the same $Z$ is shrinkable. Its internal midpoint belongs to the fibre, and its only rooted simplex has both endpoints in that fibre. Every point of the segment, including the midpoint, is a valid representative. This is the configuration of Example 3.10/28.
- For $r=(0,0)$, $b=(1,0)$, $c=(0,1)$, $s=(-1,-2)$ and $t=(-2,-1)$, the four nonzero points are extreme by their unique coordinate extrema. The triangles $(b,c,s)$ and $(b,c,t)$ support $r$ with weights $(1,2,1)/4$ and $(2,1,1)/4$, respectively. The triangle with $b,s,t$ cannot generate $r$ because its second coordinate is negative whenever either $s$ or $t$ has positive weight. For $c,s,t$ the first coordinate gives the same obstruction. No pair lies on opposite rays about $r$. The two triangles are therefore the only rooted supports and $S=\{s,t\}$ is shrinkable.
- With $s=(-1,-1)$ and $t=(-2,0)$ in the preceding planar setup, $t-r=2(r-b)$ is on the boundary of the cone for $C=\{b,c,s\}$. The triangle $C$ is the only full-dimensional rooted simplex. The two other triangles containing $b$ and $t$ have the smaller support $\{b,t\}$, and the triangle $\{c,s,t\}$ misses $r$ by its first coordinate. For the smaller support $\{b,t\}$, replacement of $t$ by $s$ fails since the second coordinate of $s$ is negative. Testing full-dimensional simplices alone would miss this obstruction.

Every collinear configuration is primitive. With at least three points, a proposed fibre containing an interior point must contain both endpoints by test 1. Each point strictly between them would have to be in the fibre by test 2, so the fibre would be all of $Z$. A fibre of size at least two that contains no interior point is the two endpoints, which fails test 2 at each interior point. With at most two points no size is eligible. If all points of $Z$ are extreme in $Z$, there are no rooted simplices and every proper set of size at least two is shrinkable.

## Evidence

In the shared configuration of Example 3.12/30, $c$ is between $b$ and $d$, and $a$ lies off their line. For $S=\{a,b,c\}$ the printed choice $A=S$ makes the (T1) inclusion an equality. With $A=Z$, the premise holds because $a\in E(Z)\cap S$, and $c\in E(S)\setminus E(Z)$ witnesses the claimed failure. [arXiv v1, p. 15](https://arxiv.org/pdf/2103.01581v1#page=15) · [Journal, p. 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=16)

A local standalone Lean check of `Shrink47Resolution.shrinkable_iff` establishes, for finite $X,S$ in a real module with decidable equality, that $S$ occurs as a nontrivial resolution fibre exactly when $S\subseteq X$, $1<|S|<|X|$, and tests 1 and 2 hold. The resolution uses a projection into a finite base with an arbitrary convex geometry and arbitrary fibre geometries. The theorem proves necessity and the canonical affine construction directly, including both closure identities in (2). It uses the minimal-support predicates of `Shrink47Formal`. The local compiler and axiom audit record exit code zero with Lean 4.35.0, pinned Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, and two threads. The endpoint's axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The standalone cone equivalence `Shrink48Pairs.replacement_iff_cone` is checked in the companion primitivity evidence.

The full mathematical proof is also available in the public issue discussion. Availability of the full standalone Lean sources and their audit output at a stable public revision remains unverified. The canonical D5 publication and its remote audit are separate from this local check. [Public proof](https://github.com/the-omega-institute/trureturing/issues/37147#issuecomment-7302016048)

## Triage

The characterization and construction answer Problem 4.7/47 for all finite affine convex geometries in the source's domain, by the proof above. The pair test for the separate primitivity question has its own dossier. [Problem 4.8/48](cantone-2021-affine-primitivity.md)

## ASSUMED-UNVERIFIED

The cited proper-face equivalence and relative-interior formulations are supported by ordinary mathematical proof and source citation. The local Mathlib checks have no project freeze. The literature comparison establishes earlier abstract and geometric ingredients. Full forward-citation coverage and priority for the exact criterion remain unverified. The journal's closing notes raise a separate extension with background points $Q$, where closure is $P\cap\operatorname{conv}(A\cup Q)$. The theorem here uses the stated affine domain $Q=\varnothing$. [Journal §6, item 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=34)
