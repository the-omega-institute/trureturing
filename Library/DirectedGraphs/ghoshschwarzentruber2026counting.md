---
bibkey: ghoshschwarzentruber2026counting
authors: Avijeet Ghosh, François Schwarzentruber
year: 2026
title: On Counting Graphs for Modal Logic with Counting
doi: 10.48550/arXiv.2610.26187
url: https://arxiv.org/abs/2610.26187v1
claim: "Conjecture 38 asks whether the recursive limit of a counting formula is an adherence point of its equal-branching tree probability sequence. Conjecture 43 proposes a zero–one law for majority logic under full Boolean bias."
strata_touched:
  - D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation
  - D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture43Refutation
license: CC-BY-4.0
triage: anchor
---

## Verified locator

DOI: 10.48550/arXiv.2610.26187

Source: https://arxiv.org/abs/2610.26187v1

Section 6.3, p. 16, states:

> Conjecture 38. $\lim_{n\to+\infty}\mu'_n(\phi)$ is equal to some adherence point of $(\mu^T_n(\phi))_{n\in\mathbb N}$.

The author names and title match the arXiv record, the pinned PDF and DataCite. The arXiv submission date is 19 October 2026. DataCite records CC BY 4.0. [Pinned PDF](https://arxiv.org/pdf/2610.26187v1) · [DataCite record](https://api.datacite.org/dois/10.48550/arXiv.2610.26187)

Appendix B.1, p. 21, contains Definition 40 (full Boolean bias), Example 42 (marginals $1/3$ and $1/5$), and Conjecture 43 (the proposed zero–one law for all majority formulas). Appendix B permits comparisons of the form $\#\varphi\ge\#\psi$ within the Boolean grammar of Section 3.2. With independent atom truth values, $\mathbb{P}(\neg q)=4/5$ for $\mathbb{P}(q)=1/5$. Example 42 uses $3/5$ for that complement. The correct assignment weights in the order $(p,q)$, $(p,\neg q)$, $(\neg p,q)$, $(\neg p,\neg q)$ are $1,4,2,8$ divided by $15$. [Appendix B](https://arxiv.org/html/2610.26187v1#A2) · [Conjecture 43](https://arxiv.org/html/2610.26187v1#Thmtheorem43)

## Mathematical dependencies

- Section 3.2 and Definitions 3, 5 and 8 supply the grammar, Kripke truth, modal depth and direct-subformula set. Section 4.2 defines the finite probability by a labelled-tree count ratio at the modal depth. Example 10 distinguishes child positions. Fact 15 realizes the counting model by indexed child subexecutions. Proposition 25 uses independent trials at the leaves. Appendix A counts over separate atom subsets. Together these support independent uniform bits at each indexed vertex and atom. The defining count ratio uses the actual sum of the level sizes. The displayed denominator in Section 4.2 uses the binary vertex count $2^{d+1}-1$. For equal branching $n$ the ratio instead uses $\sum_{j=0}^{d}n^j$ vertices at depth $d$.
- Section 6.2 gives the depth-one identity immediately before Definition 26 on p. 13. Definition 13 supplies local consistency with the recorded child truth values. Definition 26 says “some successor.” The equation in the proof of Fact 30 on p. 14 prescribes a probability at each particular index. The two constraints give the same probability for the witness because the common prescribed limit is zero.
- Theorem 28 on p. 13 concerns existence of the recursive limit for all formulas. The witness calculation gives recursive probability one for each positive root branching and hence an actual limit of one. The Lindeberg–Feller and Cramér–Wold arguments in the paper are outside the dependencies of this proof.
- Proposition 25 and Example 27 use a parity witness. Its equal-branching sequence has a subsequence of value one, so that example supplies the adherence point it needs. The tie-count witness for Conjecture 38 and its diagonal and recursive calculations are derived here.

- Section 4.1 fixes the labelled vertex set and the distinguished vertex and ranges over directed adjacency relations, including self-loops, and valuations. Appendix B.1 specifies atom independence for the Boolean bias calculation and leaves the biased graph measure implicit. The Conjecture 43 refutation uses an independent copy of the product valuation at each vertex, independently of uniform adjacency. Its witness has probability $1/3$ at every positive graph order. The literal Section 4.1 uniform ratio instead gives that witness probability $1/2$. Under uniform valuations, distinct events such as $p$ and $q$ have equal probability. [Section 4.1](https://arxiv.org/html/2610.26187v1#S4.SS1) · [Definition 40](https://arxiv.org/html/2610.26187v1#Thmtheorem40)

## Literature scope

The preregistration checked exact and topical arXiv queries, Crossref, the OpenAlex DOI record, repository issue and code searches, and general web results. The recorded scope yielded the source paper and no prior settlement for this counterexample. Some web and citation requests returned challenges, rate limits or unrelated results. [Issue #44937](https://github.com/the-omega-institute/trureturing/issues/44937)

The Conjecture 43 preregistration records a separate search for an exact settlement and the access limits of that search. [Issue #44965](https://github.com/the-omega-institute/trureturing/issues/44965)
