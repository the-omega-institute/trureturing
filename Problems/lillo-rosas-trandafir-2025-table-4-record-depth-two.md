---
slug: lillo-rosas-trandafir-2025-table-4-record-depth-two
bibkey: lillorosastrandafir2025recordenumeration
doi: 10.48550/arXiv.2510.12536
url: https://arxiv.org/abs/2510.12536v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyColoring/RootedCoordinates
---

# The second column of Lillo–Rosas–Trandafir Table 4

## Problem

> It appears that the second column of this table is https://oeis.org/A083483: Number of (unrooted) forests with two connected components and 𝑛 vertices.

For every integer $n\ge1$, take labelled trees on $\{0,\ldots,n\}$ rooted at $0$. A positive vertex is a record if its label exceeds every strict ancestor's label. Its depth is the number of edges on the unique path to the root. Show that the number of these trees whose record depths sum to two equals the number of unrooted spanning forests on $\{1,\ldots,n\}$ with exactly two connected components. Components are unordered and singletons count. The paper's distinguished root $\circ$ is represented by $0$ and lies outside the Table 4 index $n$. [Section 6, item 2, p. 20](https://arxiv.org/pdf/2510.12536v1#page=20) · [Tree conventions, §2, pp. 3–4](https://arxiv.org/pdf/2510.12536v1#page=3) · [Preregistration #45921](https://github.com/the-omega-institute/trureturing/issues/45921)

## Motivation

Table 4 gives the coefficients of the record-depth-sum polynomials. Its $k=2$ column begins $0,1,3,15,110$ at $n=1$. It agrees with the counts of acyclic graphs with two components on the same positive labels. Deletion and attachment at component maxima explain the equality by an edge-preserving correspondence. [Source note](../Library/GraphMetrics/lillorosastrandafir2025recordenumeration.md) · [OEIS A083483](https://oeis.org/A083483)

## Gap

The preprint describes the match as an observation. Its §2.1 and Lemma 2.5 give the general decomposition and attachment rule for record blocks. Lillo and Rosas identify the root of each record block with its largest label. A083483 records the labelled forest count and cites Liu and Chow. The screened sources give these antecedents and the numerical observation. The journal text and complete forward citations remain outside the screen. [Lillo–Rosas–Trandafir, §2.1–2.2](https://arxiv.org/pdf/2510.12536v1#page=5) · [Lillo–Rosas, §2](https://arxiv.org/pdf/2612.18870v1#page=4) · [Liu–Chow](https://doi.org/10.1137/0605038)

## Route

Every root child is a record of depth one. A deeper record contributes at least two and has a root-child ancestor contributing one. Thus total depth two means exactly two children of the root and all records at depth one. Deleting $0$ leaves two acyclic components. Within each component, its largest vertex is a record, so it is the child that was adjacent to $0$.

In a two-component forest, add $0$ and one edge from $0$ to the largest label in each component. Each positive vertex reaches $0$ along its component's path to that maximum. This construction gives a connected acyclic graph, and the two maxima are its only positive records. All positive–positive edges are preserved in both directions. Deleting the new root restores the starting forest, and reattaching a deleted root restores exactly its old incident edges.

## Falsifier

A depth-sum-two tree with a deeper record, a failure to obtain exactly two components, a change to any positive–positive edge, or a failure to recover either labelled input would falsify the proposed correspondence. At $n=1$ both classes are empty. At $n=3$ the forest with edge $1$–$3$ and singleton $2$ tests both attachment to a nontrivial maximum and attachment to a singleton.

## Evidence

The graph-tree carrier has Mathlib's `IsTree` predicate on `SimpleGraph (Fin (n + 1))`. Its statistic sums graph distance to $0$ over the positive vertices exceeding every strict ancestor. The forest carrier has `IsAcyclic` and `Nat.card F.ConnectedComponent = 2` on `SimpleGraph (Fin n)`, with $x$ representing the paper label $x+1$. The Lean equivalence `DuchiLillo.DepthTwo.recordDepthTwoEquiv` constructs both labelled graph maps and proves their inverse identities. The theorem `DuchiLillo.DepthTwo.card_eq` takes cardinalities of this equivalence for every natural $n$.

## Triage

- The depth-sum constraint forces the two root attachments to be exactly the component maxima. This explains the $k=2$ column through rooted graph structure and accounts for the empty boundary case.
- The correspondence also applies at $n=0$, where both classes are empty. The preprint's Table 4 starts at $n=1$.
- Duchi et al. Corollary 3.7 concerns the different tree-to-tree restriction from having no doubly record-covering pair to having the largest label adjacent to the root. The proof here uses their formal graph and record-block interfaces. Other columns of Table 4 and the question of unimodality are outside this result. [Duchi et al. Corollary 3.7](https://arxiv.org/pdf/2601.07938v1#page=17) · [Issue #45916](https://github.com/the-omega-institute/trureturing/issues/45916)

## ASSUMED-UNVERIFIED

The journal version's full text and complete forward citations were inaccessible to the bounded literature screen. Historical priority for the exact labelled correspondence remains unresolved. [Journal DOI](https://doi.org/10.1016/j.disc.2026.115517)
