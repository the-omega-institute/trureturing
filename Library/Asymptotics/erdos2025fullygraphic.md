---
bibkey: erdos2025fullygraphic
authors: Péter L. Erdős, István Miklós, Lajos Soukup
year: 2025
title: Fully graphic degree sequences and P-stable degree sequences
doi: 10.1016/j.aam.2024.102805
url: https://arxiv.org/abs/2405.12013v2
claim: "Conjecture 6.1 asks for a single polynomial bounding the downward perturbation ratio up to finitely many graphic exceptions per P-stable family, with a restricted version for simple regions."
strata_touched: []
license: citation-only
triage: anchor
---

# Fully graphic degree sequences and P-stability

## Verified locator

DOI 10.1016/j.aam.2024.102805, *Advances in Applied Mathematics* **163**
(2025), article 102805. The journal article locates Lemma 5.9 on p. 24,
Conjecture 6.1 on p. 26, and Theorem 6.2 on p. 27.
[Journal text](https://real.mtak.hu/216902/1/1-s2.0-S0196885824001374-main.pdf)

Source https://arxiv.org/abs/2405.12013v2. In this version, (SR) is on
p. 1, Eq. (1) and P-stability are on p. 2, Lemma 5.9 is on p. 18,
Conjecture 6.1 is on p. 19, and Theorem 6.2 is on p. 22.
[arXiv v2 PDF](https://arxiv.org/pdf/2405.12013v2)

## Definitions and scope

Equation (1) sums the counts of simple graphs on fixed labels with
two distinct coordinates decreased by one, divided by the number
realizing the base graphic vector. Each summand corresponds to an
unordered pair of labels. The P-stability polynomial can depend on the
family and must bound the ratio for every graphic member. Nongraphic
members are permitted in the family.

Conjecture 6.1 quantifies first over one polynomial and then over all
P-stable families, allowing finitely many graphic exceptions per family.
It explicitly proposes the restricted quantifier over P-stable simple
regions as well. In (SR), a simple region is a union of whole boxes
$D(n,\Sigma,c_1,c_2)$, with fixed length $n$, degree sum $\Sigma$ and
degrees bounded above by $c_1$ and below by $c_2$. A fully graphic region
has only graphic members. The degree-wise counterfamilies in the dossier
refute the unrestricted clause. The question for P-stable simple regions
remains open.
[Conjecture 6.1](https://arxiv.org/pdf/2405.12013v2#page=19) ·
[Problem dossier](../../Problems/erdos-miklos-soukup-p-stable-universal-polynomial.md)

## Half-graph and comparison

Lemma 5.9 uses the uniquely realizable split half-graph $h_m$ on $2m$
vertices. With a clique $B_1,\ldots,B_m$, an independent set
$A_1,\ldots,A_m$ and cross edges $A_iB_j$ for $i\le j$, the labels in
the order $B_m,\ldots,B_1,A_1,\ldots,A_m$ give the nonincreasing vector
in Eq. (73). The edge display uses the clique on the latter half of
its labels, which is incompatible with that nonincreasing label
order. In Eq. (74) the coordinate formula increases the degrees of
$B_1$ and $A_m$ in the order of Eq. (73). The expanded vector in
Eq. (74) omits the remaining entry $m$ for $m\ge3$. The count needed
for the dossier is the lower bound for $m\ge2$.
[Lemma 5.9, Eqs. (73)–(74)](https://arxiv.org/pdf/2405.12013v2#page=18)

Theorem 6.2(a,c) compares the disjoint labeled realization sets for
upward, downward and mixed perturbations at distinct labels. With
$U,V,W$ the respective ratios and a graphic base vector, the bounds
are $\max(U,V)\le n^2(W+1)$ and
$W\le(n^4+n^2)\min(U,V)$. The first case of the proof of (c) requires
adding the chosen missing edge $ik$ with $k\ne i,j$ to a mixed
realization with $i$ lowered and $j$ raised. The printed $ij$
does not effect the stated degree change. The dossier derives the
bounds with this edit. Part (b) addresses same-coordinate changes
of size two separately.
[Theorem 6.2](https://arxiv.org/pdf/2405.12013v2#page=22)

## Related results and priority

- Jerrum, McKay and Sinclair, *When is a Graphical Sequence Stable?*
  in *Random Graphs*, vol. 2 (1992), is cited in the primary paper
  for the related half-graph construction and uniqueness in Lemma 8.1
  and for the construction used in Theorem 5.8. [Primary paper, Lemma 5.9 and references](https://arxiv.org/pdf/2405.12013v2#page=18)
- Péter L. Erdős, Ervin Győri, Tamás Róbert Mezei, István Miklós and
  Dániel Soltész, *Half-Graphs, Other Non-stable Degree Sequences, and
  the Switch Markov Chain*, *Electronic Journal of Combinatorics*
  **28**(3) (2021), #P3.7, give the bipartite perturbation
  $h_1(s)=h_0(s)-e_{a_1}-e_{b_s}$ in Definition 1.8 and the count
  $\Theta(\lambda^s)$, $\lambda=(3+\sqrt5)/2$, in Corollary 6.2.
  The definition and path endpoints in Lemma 6.1 identify the second
  decreased coordinate as $b_s$.
  [Paper](https://doi.org/10.37236/9652) · [arXiv v2](https://arxiv.org/pdf/1909.02308v2)
- To relate that count to Lemma 5.9, keep the split half-graph's clique
  fixed. For $m\ge3$ the raised vector has cross-edge margins
  $(m,m-1,\ldots,2,2)$ on both sides up to permutation. The unique
  degree-$m$ label on each side is forced to meet every label on the
  opposite side. Delete those two labels, reducing the remaining
  margins by one, and take bipartite complement on the remaining
  $(m-1)$-by-$(m-1)$ carrier. The margins become
  $(1,2,\ldots,m-2,m-2)$ on both sides up to permutation, precisely
  those of $h_1(m-1)$. Both operations are bijections of the indicated
  bipartite realization spaces. Restoring the fixed clique embeds
  this class into the full simple-graph perturbation at $B_1,A_m$.
  This supplies a lower bound of order $\lambda^m$ for the entire
  upward ratio. The dossier gives a direct $2^{m-2}$ lower bound
  sufficient for its rescaling.
  [Erdős et al. (2021), Definition 1.8 and Corollary 6.2](https://arxiv.org/pdf/1909.02308v2) ·
  [Erdős, Miklós and Soukup, Lemma 5.9](https://arxiv.org/pdf/2405.12013v2#page=18)
- Péter L. Erdős, Gábor Lippner, Na’ama Nevo and Lajos Soukup,
  *Any fully graphic region of degree sequences can be sampled rapidly*
  (2025), give the uniform upward bound $3n^{13}$ for fully graphic
  boxes in Theorem 1.3. Section 3.1 credits and uses a known
  Tyshkevich-product construction with a half-graph and a split
  component. Its clique is joined to the half-graph and its independent
  side is anticomplete to the half-graph. With the independent side
  empty this is the universal-clique padding used here. The regional
  argument uses that construction to place sequences with large boundary
  ratios inside selected boxes. Theorem 1.3 and the 2025 comparison
  above give a uniform downward bound $6n^{19}+n^6$ on fully graphic
  simple regions.
  [Theorem 1.3](https://arxiv.org/pdf/2511.13564v1#page=4) ·
  [§3.1](https://arxiv.org/pdf/2511.13564v1#page=17)
- Gao and Greenhill's *Mixing time of the switch Markov chain and stable
  degree sequences* (2021), §6, relates P-stability and 2-stability
  with family-specific bounds. Erdős et al., *The mixing time of the
  switch Markov chains: a unified approach* (2022), Definition 1.2,
  uses the whole $\ell_1$-distance-at-most-two neighborhood. The base
  term, both distinct-label signs, the mixed term, and the two
  single-coordinate signs exhaust its nonzero counts, since changing
  the degree sum by an odd number cannot give a graphic vector. All
  these ratios are polynomially controlled on the dossier's families
  by Theorem 6.2(a–c).
  [Gao and Greenhill](https://doi.org/10.1016/j.dam.2020.12.004) ·
  [Erdős et al., Definition 1.2](https://arxiv.org/pdf/1903.06600v5) ·
  [Theorem 6.2(a–c)](https://arxiv.org/pdf/2405.12013v2#page=22)
- Erdős, Lippner, Nevo and Soukup, *P-stable degree sequence regions for
  bipartite and directed graphs* (2026), bound the upward ratio by
  $(nm)^5$ for fully $F$-free graphic boxes on two vertex classes of
  sizes $n,m$, with a possibly empty forbidden matching $F$. This is a
  bound for the bipartite and directed models.
  [Theorem 4.1](https://arxiv.org/pdf/2610.35777v1)

The dossier combines the established half-graph and padding ingredients
with exact preservation of the normalized upward ratio under
prescribed universal-only padding. It chooses the length from the
whole ratio, $n=\lceil U(h_m)^{1/k}\rceil$, to obtain P-stability and
violations of every polynomial of a prescribed degree in the same
family. None of the sources above states this rescaling and
quantifier reversal. Absolute originality and publication priority
remain **ASSUMED-UNVERIFIED**. The available citation evidence covers
the indexed arXiv results and the accessible citing work in
OpenCitations. The citation census and full-web coverage are
incomplete. [OpenCitations record](https://opencitations.net/index/api/v2/citations/doi:10.1016/j.aam.2024.102805)
