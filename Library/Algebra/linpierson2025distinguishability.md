---
bibkey: linpierson2025distinguishability
authors: Shao Yuan Lin; Laura Pierson
year: 2025
title: Distinguishability and linear independence for H-chromatic symmetric functions
doi: 10.48550/arXiv.2511.08665
url: https://arxiv.org/abs/2511.08665v1
claim: "Question 4.2.10 asks for the asymptotic proportion of target graph isomorphism classes whose H-chromatic symmetric functions span in equal source and target order."
strata_touched:
  - D5/S3/Combinatorics/Graph/Coloring/DichromaticPartitionExpansion
license: citation-only
triage: anchor
---

# Lin and Pierson on H-chromatic symmetric functions

## Verified locator

- https://arxiv.org/abs/2511.08665v1
- https://doi.org/10.48550/arXiv.2511.08665

The arXiv record lists v1. Section 1, pp. 1–2, defines the function by summing over graph homomorphisms
and bijective labelings of the target. Section 4.2, p. 31, states Questions
4.2.9 and 4.2.10. The latter counts isomorphism classes of simple targets,
with sources and targets of the same order. The numerical table begins at
order two and reports 27 of 34 classes at order five.
[Definition](https://arxiv.org/pdf/2511.08665v1#page=1) ·
[Questions and table](https://arxiv.org/pdf/2511.08665v1#page=31)

## Fixed-target conditions in the source

- Proposition 4.2.1 gives a basis when the target contains an $n$-clique.
  Proposition 4.2.2 treats a disjoint union of cliques with one clique
  of size at least three and at most $\lceil n/2\rceil$ singleton components.
  The paragraph after Proposition 4.2.1 explains that fewer than $n$
  target vertices gives a zero $m_{(1^n)}$ coefficient for every source.
  [§4.2, p. 25](https://arxiv.org/pdf/2511.08665v1#page=25)
- The text gives edgeless targets of order at least two and stars of
  order at least three as obstructions. Proposition 4.2.3 excludes
  $kK_2\sqcup(n-2k)K_1$ for $k\le\lfloor n/4\rfloor-1$.
  Proposition 4.2.4 gives codimension one for $K_n$ with one edge
  deleted. Proposition 4.2.5 assumes a false-twin pair with a
  vertex-transitive graph after deleting one twin. Proposition 4.2.6
  computes the dimension when the removed edges form a matching.
  [§4.2, pp. 26–29](https://arxiv.org/pdf/2511.08665v1#page=26)
- Propositions 4.2.7 and 4.2.8 give bases allowing loops, respectively
  for isolated vertices with loops and a path with one looped endpoint.
  [§4.2, p. 30](https://arxiv.org/pdf/2511.08665v1#page=30)

## Related deletion theorem

David P. Sumner's *Point determination in graphs*, Discrete Mathematics
**5** (1973), no. 2, 179–187, is the original reference for deletion.
Hell and Hernández-Cruz credit Sumner for the undirected result. Every
nonempty finite simple graph whose distinct vertices have distinct open
neighborhoods has a vertex whose deletion preserves that property.
Their §2, Theorem 1, proves the directed version and includes simple
graphs via symmetric digraphs. Repeated deletion gives the induced
subgraphs of every positive order used in the proof.
[Sumner](https://doi.org/10.1016/0012-365X(73)90109-X) ·
[Hell and Hernández-Cruz, §§1–2](https://arxiv.org/pdf/1308.0377v1#page=2)

## Monomial normalization

The defining labeling sum is unambiguous. In the ordinary monomial basis,
each distinct monomial of partition type $\mu$ occurs once. The ordered
distinct-index sum displayed on p. 1 of Lin–Pierson v1 gives each such
monomial $\prod_{j\ge1}r_j(\mu)!$ times, where $r_j(\mu)$ counts parts of size
$j$. For $(1,1)$ in two variables the display gives $2x_1x_2$. The scale
on p. 2 uses the ordinary convention, in agreement with Eagles et al.,
Lemma 2 and Definition 3. For a target of order $m$, the coefficient per
distinct monomial is the fiber count times
$(m-\ell(\mu))!\prod_{j\ge1}r_j(\mu)!$. These positive column factors preserve
rank over $\mathbb Q$. [Lin–Pierson, pp. 1–2](https://arxiv.org/pdf/2511.08665v1#page=1) ·
[Eagles et al.](eagles2022hchromatic.md)

## Prior results and scope

Gessel and Li, following Read, describe the decomposition into independent
blocks given by equal open neighborhoods. Their Figure 3 enumerates
point-determining classes through order five. Pólya's enumeration gives
the leading unlabeled graph count, and Wright gives further asymptotics
for that count. Kaul and Mudrock discuss the almost-all result for
point-determining unlabeled graphs in the study of distinguishing
chromatic numbers. [Gessel–Li](../Asymptotics/gesselli2011pointdetermining.md) ·
[Flajolet–Sedgewick, Example II.5](https://ac.cs.princeton.edu/home/AC.pdf#page=119) ·
[Wright](https://doi.org/10.1007/BF01350794) ·
[Kaul–Mudrock](https://arxiv.org/abs/2409.06063)

Eagles et al. §9.1 asks about spanning with a fixed noncomplete target.
Lin and Pierson §4.2 give specific spanning families, obstructions, and
finite counts. The fixed-target criterion from exact pullback rows and
its application to the limiting proportion were absent from these
sources and from the repository base examined for the dossier. This
search leaves publication priority beyond the examined sources open.
[Eagles et al., §9.1](https://arxiv.org/pdf/2011.06063v2#page=35) ·
[Lin–Pierson, §4.2](https://arxiv.org/pdf/2511.08665v1#page=24) ·
[Problem dossier](../../Problems/lin-pierson-2025-h-chromatic-spanning-proportion.md)

## Fixed-source question

Question 4.3.6 fixes one source of order $n$ and varies loop-permitted
targets of the same order. It asks for spanning families at $n=8,9,10,11$.
Proposition 4.3.1 rules out spanning from order 12. Examples 4.3.2–4.3.5
give positive families at orders 4–7. Eagles et al. Proposition 9.1
treats the loopless case. The homomorphism-count transformations of
Curticapean, Dell and Marx concern subgraph-counting parameters.
[Question 4.3.6](https://arxiv.org/html/2511.08665v1#S4.SS3.Thmtheorem6) ·
[Eagles et al., §9.1](https://arxiv.org/pdf/2011.06063v2#page=35) ·
[Curticapean–Dell–Marx](https://arxiv.org/abs/1705.01595) ·
[Fixed-source dossier](../../Problems/lin-pierson-2025-fixed-source-h-chromatic-bases.md)
