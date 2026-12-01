---
slug: cantone-2021-affine-primitivity
bibkey: cantone2021resolutions
doi: 10.37236/10328
url: https://arxiv.org/pdf/2103.01581v1
triage: theorem
motivation_gids:
  - D5/S3/QuantumBounds/FacetRigidityBridge.rigidity_facet_bridge
---

# Geometric criterion for primitive finite affine convex geometries

## Problem

“Geometrically characterize when an affine convex geometry is primitive.” This is Problem 4.8 in arXiv v1 and Problem 48 in the journal. The geometry is induced by a finite nonempty set $Z$ of distinct points in real affine space, with closure $A\mapsto Z\cap\operatorname{conv}(A)$. Primitivity means there is no resolution with a base of size at least two and a fibre of size at least two. [arXiv v1, p. 21](https://arxiv.org/pdf/2103.01581v1#page=21) · [Journal, p. 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=26)

## Motivation

A test for a proposed fibre still leaves a search over subsets. The geometric dependencies give a single set of implications that can be computed from the coordinates. Starting from pairs then suffices both to decide primitivity and to find a nontrivial fibre when one exists. The frozen facet theorem provides related background on supporting functionals and the geometry of a convex hull.

## Gap

The source characterizes abstract shrinkability by closed sets and extreme points. These criteria express primitivity as the absence of a shrinkable subset. Section 4.1 seeks a geometric criterion, gives a proper-face condition for a proposed fibre, and leaves Problems 47 and 48 unresolved there. In the related paper *Choice resolutions*, Appendix Lemma 7 (p. 740) gives necessary pair-to-point rules for candidate fibres from small-menu choice data. The contribution below is a complete system of coordinate-derived unary and binary implications for affine shrinkability. The pair test uses their least closures to eliminate the search over proposed fibres. [arXiv v1 §4.1](https://arxiv.org/pdf/2103.01581v1#page=18) · [Journal §4.1, p. 22](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=22) · [Journal Problems 47 and 48, p. 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=26) · [Choice resolutions](https://doi.org/10.1007/s00355-020-01285-9) · [Shrinkability dossier](cantone-2021-affine-shrinkability.md)

## Route

### Geometric pair test

For each inclusion-minimal support $C\subseteq Z\setminus\{r\}$ with $r\in Z\cap\operatorname{conv}(C)$, use these implications on subsets of $Z$:

- For each $c\in C$, use $\{r\}\to c$.
- For each $s\in C$, form the translated cone $K=r+\operatorname{cone}\{r-b:b\in C\setminus\{s\}\}$. For each $t\in Z\setminus K$, use $\{s,t\}\to r$.

A subset satisfies an implication if containing all its premises forces it to contain its conclusion. Write $H(U)$ for the least set containing $U$ that satisfies every implication. It exists because $Z$ satisfies every rule and arbitrary intersections preserve rule satisfaction. Equivalently, start with $U$ and add conclusions until every rule is satisfied. A finite ground set ensures termination, and every newly added point belongs to every rule-closed superset of $U$ by induction.

**The geometry on $Z$ is primitive if and only if $H(\{a,b\})=Z$ for every two distinct points $a,b\in Z$.** If $H(\{a,b\})$ is proper, it is a shrinkable set and is contained in every shrinkable set containing $a,b$.

### Proof

The unary implications express exactly the inside-root condition from the shrinkability theorem. Consider a rule-closed $S$ and a rooted simplex $(r,C)$ with $r\notin S$. If $s,t$ are distinct points of $C\cap S$, then replacing $s$ by $t$ leaves precisely $C\setminus\{s\}$. This fails to support $r$ by minimality, so the corresponding cone is missed and $\{s,t\}\to r$ forces $r\in S$. Thus $C\cap S$ has at most one point. When it is $\{s\}$, every $t\in S$ must be in the cone, since any missed cone produces the same contradiction. The rule-closed sets therefore satisfy both geometric tests.

Conversely, suppose $S$ satisfies both geometric tests. Every unary implication whose premise is in $S$ is satisfied by the inside-root test. If a binary implication has both premises in $S$ and its root outside, then the second geometric test, with the support vertex $s$ in $S$, requires a successful replacement by $t$. This contradicts the cone exclusion that produced the rule. Therefore both tests together are equivalent to being rule-closed. The shrinkability theorem identifies the rule-closed sets of sizes $2$ through $|Z|-1$ with the shrinkable sets.

If a pair generates a proper set, that set is rule-closed and has at least two points. Conversely, any shrinkable set $S$ contains a pair whose closure stays inside $S$. This proves the criterion and the witness assertion.

### Computing the tests

With $n=|Z|$ and $\delta=\dim\operatorname{aff}(Z)$, minimal supports are affinely independent and have size at most $\delta+1$. Enumerate candidate supports of these sizes in intrinsic affine coordinates, and use affine independence and strictly positive barycentric coordinates to determine whether each candidate supports its root minimally. There are $O_\delta(n^{\delta+2})$ rooted candidates. Their rules need $O_\delta(n^{\delta+3})$ membership tests in the indicated cones. After a change to intrinsic coordinates, each candidate or cone test uses bounded-size linear algebra for fixed $\delta$. With $m$ stored rules, a queue and premise incidence lists give $O(n+m)$ operations per seed pair by processing a point only when it first enters. These are arithmetic operation counts for fixed intrinsic dimension. Input dimension reduction and bit complexity are outside this bound.

## Falsifier

A proper pair closure in a primitive geometry, or a nontrivial resolution of a geometry in which every pair generates $Z$, would refute the criterion.

- With one point there are no pairs. With two points the only pair already equals $Z$. Both geometries are primitive.
- If $Z$ is in convex position and has at least three points, there are no rules. Each pair is a proper fixed set.
- If $Z$ is collinear and has at least three points, an initial pair either consists of the endpoints or contains an interior point. An interior point forces both endpoints by unary rules. With both endpoints, every interior point is forced by a binary rule for the rooted segment with those endpoints. Each pair therefore generates $Z$.
- For $Z=\{(0,0),(1,0),(2,0),(0,1)\}$ the only rooted simplex has the midpoint as its root and the segment endpoints as support. Every pair in the segment generates all three segment points. For endpoints, the failed replacement of one by the other produces the root. For a midpoint and an endpoint, a unary rule supplies the missing endpoint. A pair containing the off-line point generates $Z$: if the other point is an endpoint, replacing that endpoint by the off-line point fails and forces the midpoint. If the other point is the midpoint, the unary rules already force both endpoints. Thus a proper pair closure detects nonprimitivity even though every two-point set fails to be a fibre.

## Evidence

The proof uses only the given coordinates, rooted convex-hull incidences and finite rule propagation. The pair test is separate from the paper's closed-set recognition procedure and from testing every candidate subset by the Problem 47 cone criterion. [arXiv v1, Theorem 3.8, p. 11](https://arxiv.org/pdf/2103.01581v1#page=11) · [arXiv v1, §4.1, p. 18](https://arxiv.org/pdf/2103.01581v1#page=18) · [Journal, Theorem 26, p. 13](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=13) · [Journal, Theorem 43, p. 24](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=24) · [Journal, Problem 48, p. 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=26)

A local standalone Lean check of `Shrink48Pairs.pair_test_iff_primitive` establishes the equivalence between whole-ground generation from every distinct pair and absence of a nontrivial resolution for finite point sets in a real module with decidable equality. Its companion `Shrink48Pairs.pair_test_excludes_resolution` excludes resolutions over base label types in arbitrary universes, while a failed test has a canonical witness using labels in the ambient point type. The check includes `Shrink48Pairs.rule_iff_unary_or_outside_cone` and the least-closure lemmas, and uses the full semantic resolution bridge from Problem 47. The local endpoint check records exit code zero using Lean 4.35.0, pinned Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, and two threads. The endpoint's axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. Availability of the full standalone sources and audit output at a stable public revision remains unverified, and the canonical D5 remote audit is separate. [Public proof](https://github.com/the-omega-institute/trureturing/issues/37147#issuecomment-7302016048)

## Triage

The pair test answers the geometric primitivity question for every finite affine convex geometry in the source's domain. Its geometric input and finite closure computation also yield a certificate of nonprimitivity when a seed pair has proper closure.

## ASSUMED-UNVERIFIED

The arithmetic complexity estimate is supported by the ordinary mathematical proof above. The local Lean rule table and hull are noncomputable definitions over arbitrary real modules, and the check has no project freeze. The paper's domain requires nonempty ground sets, while the Lean pair criterion also covers the empty set vacuously. Full forward-citation coverage and priority for the pair criterion remain unverified. [Problem 4.7/47 and Lean scope](cantone-2021-affine-shrinkability.md)
