---
bibkey: alghafridossouolory2026connectedsets
authors: Ahmed Alghafri, Audace A. V. Dossou-Olory
year: 2026
title: "Graphs with a given number of cut vertices and the fewest connected induced subgraphs"
doi: 10.48550/arXiv.2612.00029
url: https://arxiv.org/abs/2612.00029v1
claim: "Conjecture 1 gives the least chain score and all minimizing graphs at fixed order and cut count. Conjecture 51 gives a lower bound for a marked set in a 2-connected graph. Section 8.4(4) asks for the unicyclic minimizers at fixed order and cut count."
strata_touched:
  - D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments
  - D5/S3/Combinatorics/Graph/Cactus/CycleIntervals
  - D5/S3/Combinatorics/Graph/Cactus/Reattachment
  - D5/S3/Combinatorics/Graph/Cactus/BundleMaximum
  - D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint
  - D5/S3/Combinatorics/Graph/CutVertexChains/Conjecture1
  - D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51
  - D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum
license: CC-BY-4.0
triage: anchor
---

# Connected sets through marked vertices

Section 8.3 defines the triangular cost $T(g)=g(g+1)/2$ and the minimum
$\mu_\ell(m)$ of the total triangular cost over nonnegative integer
compositions of $m$ into $\ell$ parts. Conjecture 51 asserts
$N(B)_S\ge 1+\mu_\ell(k-\ell)$ for a 2-connected graph of order $k$
and a marked set of size $\ell\ge1$.
Lemma 52 establishes the cases of at least half the vertices marked,
marks on a common cycle, and order at most nine.

[Version 1, Section 8.3](https://arxiv.org/html/2612.00029v1#S8.SS3)

## Verified locator

- DOI: 10.48550/arXiv.2612.00029
- URL: https://arxiv.org/abs/2612.00029v1
- Locator: §8.3, “Blocks with more roots,” including the definition of the gap minimum immediately before Conjecture 51 and the three restricted cases in Lemma 52. [Source text](https://arxiv.org/html/2612.00029v1#S8.SS3)
- Version 1, §1.2, Conjecture 1 and Eq. (1). The minimum ranges over all finite simple connected graphs of order $n$ with exactly $c$ cut vertices, for $n\ge3$ and $1\le c\le n-2$. The conjecture identifies the least score and all minimizers by the ordered chains. [Conjecture 1](https://arxiv.org/html/2612.00029v1#Thmtheorem1)
- Version 1, §2.3, Lemma 6 (G1), rooted gluing counts. [Source text](https://arxiv.org/html/2612.00029v1#S2.SS3)
- Version 1, §2.4, Lemma 8, connected sets through marked cycle vertices. [Source text](https://arxiv.org/html/2612.00029v1#S2.SS4)
- Version 1, §6.2, Lemma 32, change in total after moving one branch. [Source text](https://arxiv.org/html/2612.00029v1#S6.SS2)

## Unicyclic graphs at fixed order and cut count

Version 1, §8.4(4), printed p. 39. The question refers to Dossou-Olory’s Problem 4.1. The source counts nonempty vertex sets that induce a connected graph. A cut vertex is one whose deletion disconnects the graph. Its unicyclic graphs are finite, simple, and connected, with equal vertex and edge counts. [Versioned PDF](https://arxiv.org/pdf/2612.00029v1#page=39) · [Problem 4.1](https://doi.org/10.61091/jcmcc128-07)

> Unicyclic graphs [10, Problem 4.1] for 5 ≤ c ≤ n − 5, and for c = n − 3.

Corollaries 3 and 49 give unicyclic minimizers in the low-cut and deficit-four cases covered by those corollaries. Dossou-Olory’s Theorem 9 gives the unique minimum among all unicyclic graphs of order n ≥ 3, attained by the triangle tadpole. It has n − 3 cut vertices and count (n² + 3n − 4)/2, so the same formula and equality case hold under the deficit-three restriction. [Theorem 9](https://arxiv.org/pdf/1812.02422v2#page=7)

## Gluing and connected sets in cactus bundles

Lemma 6 gives the total and rooted counts after attaching rooted graphs.
For a one-vertex core, (G1) gives the product of the rooted counts plus
the sum of the root-avoiding counts for the total. Lemma 8 counts
connected sets through a specified nonempty set of cycle vertices.
With one marked vertex in a cycle of length k, the rooted count is
$1+\binom{k}{2}$ and the root-avoiding count is $\binom{k}{2}$.
An edge block contributes 2 and 1 respectively. Lemma 32 gives the
total-count difference for two attachments of the same branch.
[Version 1, §§2.3, 2.4 and 6.2](https://arxiv.org/pdf/2612.00029v1)

Dossou-Olory, Alghafri, and Gnonlonfoun ask for extremal cacti with
prescribed cycle length in §5.3(3) of *Extremal cacti for the number of
connected sets*. Their Lemmas 4–5 give the one-vertex gluing counts and
the re-hanging comparison. Section 3, Parts 1–2, gives the bundle
reduction for a positive cycle count. Equation (2) gives the total for
cycles of arbitrary lengths meeting at a common vertex with pendant
edges. The common-length maximum, isomorphism classification, and
attainment on the prescribed finite carrier are formalized in the
repository. [Version 1, §5.3(3)](https://arxiv.org/pdf/2612.02504v1#page=17)
