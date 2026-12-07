---
bibkey: gravel2019unicyclic
authors: Claude Gravel, Daniel Panario, David Thomson
year: 2019
title: Unicyclic strong permutations
doi: 10.1007/s12095-019-00384-4
url: https://arxiv.org/abs/1809.03551v3
claim: "The v3 preprint states Conjecture 1 for the prescribed composition in even dimension and gives the relation between successive rounds in Remark 1."
strata_touched: []
license: citation-only
triage: anchor
---

# Unicyclic strong permutations

Claude Gravel, Daniel Panario and David Thomson, *Unicyclic strong permutations*, *Cryptography and Communications* **11**(6), 1211–1231 (2019), published online 19 July 2019. The text used for the theorem statement is arXiv v3, stamped 11 July 2019. The arXiv record lists the nonexclusive distribution license. [Crossref](https://api.crossref.org/works/10.1007/s12095-019-00384-4) · [arXiv version history](https://arxiv.org/abs/1809.03551v3) · [arXiv license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)

## Verified locator

- DOI 10.1007/s12095-019-00384-4. The journal preview's abstract says, “We observe empirically that for n even, our construction does not provide unicyclic permutations.” The journal body and its exact conjecture numbering remain unverified. [Publisher preview](https://link.springer.com/article/10.1007/s12095-019-00384-4)
- Versioned source https://arxiv.org/abs/1809.03551v3. The PDF SHA-256 is 2ee1a9df72b3b2538e24ca4cc2818c75d94bce8fa7261d8408d5868b827e645b. [Versioned PDF](https://arxiv.org/pdf/1809.03551v3)
- Section 1 gives the canonical degree-bounded residue representation and Definition 1, P2, requires a single cycle of length $2^n$. Section 2.1, equation (3), places round zero first. The exponent of round $k$ is the positive representative $2^n-2^k-1$ for the even dimensions in Conjecture 1. The perturbation is fixed across the rounds. [Printed pp. 1–2](https://arxiv.org/pdf/1809.03551v3#page=1) · [Printed pp. 3–4](https://arxiv.org/pdf/1809.03551v3#page=3)
- Remark 1 gives the squaring relation between rounds. Section 4.1 states Conjecture 1 for the entire composition. The single-round experiments elsewhere in the paper concern a different cycle question. [Remark 1, p. 5](https://arxiv.org/pdf/1809.03551v3#page=5) · [Conjecture 1, p. 12](https://arxiv.org/pdf/1809.03551v3#page=12)
- The first preprint phrases Conjecture 1 as $J_n=\varnothing$ for even $n$, where $J_n$ collects irreducibles producing a full cycle for a specific perturbation. The following sentence reports testing all perturbations through dimension 30. The second preprint has the full-composition wording retained in v3. [v1, p. 10](https://arxiv.org/pdf/1809.03551v1#page=10) · [v2, p. 12](https://arxiv.org/pdf/1809.03551v2#page=12)

## Proof and attribution

For $n=2h$ the composition has sign equal to the sign of $h$ iterations of Frobenius. In the quotient field the positive-power rounds are $s_k=F^k\circ J\circ T_\beta$, where $F$ is squaring, $J$ is inversion extended by $J(0)=0$, and $T_\beta$ adds the common perturbation. The identity uses the multiplicative group order off zero and positivity of the exponent at zero. Pairing consecutive rounds using the authors' squaring relation leaves one factor of $\operatorname{sgn}(F)$ per pair.

For $h\ge2$, the involution $F^h$ fixes $2^h$ elements. Its nonzero fixed points are the $2^h-1$ roots of $x^{2^h-1}=1$ in the cyclic multiplicative group of order $2^{2h}-1$. The remaining elements contribute $2^{h-1}(2^h-1)$ transpositions, an even number. A full $2^n$-cycle is odd. For $n=2$ the exponents are $2$ and $1$, so the composition $x\mapsto(x+\beta)^2+\beta$ fixes $\beta$ and $\beta+1$. The proof covers every irreducible modulus and every perturbation via the canonical coefficient bijection. [Complete proof dossier](../../Problems/gravel-panario-thomson-even-dimensional-unicyclic-permutations.md) · [Original issue and candidate attribution](https://github.com/the-omega-institute/trureturing/issues/37242)

## Literature scope

The bounded review found no earlier full proof or counterexample for the exact v3 composition. The exact-title and citation searches had incomplete full-text coverage, so priority remains undetermined. The original issue is the project record for this question. Its registration comment identifies the event as verification of the already proposed candidate. [arXiv title query](https://export.arxiv.org/api/query?search_query=all%3A%22unicyclic%20strong%20permutations%22&max_results=20) · [Semantic Scholar citation records](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s12095-019-00384-4/citations?limit=100&fields=title,year,externalIds,abstract) · [Issue registration](https://github.com/the-omega-institute/trureturing/issues/37242#issuecomment-7302794027)

- Gravel and Panario's *Feedback linearly extended discrete functions* cites the source as reference [8]. The full arXiv v5 text studies a different linear-extension construction. [arXiv v5](https://arxiv.org/pdf/1908.09422v5) · [Journal DOI](https://doi.org/10.1142/S0219498823500512)
- The abstract and references of *Tangent-Chebyshev maps over finite fields* concern the functional graphs of rational maps and cite the source as reference [13]. [Publisher record](https://link.springer.com/article/10.1007/s12095-022-00565-8)
- The available abstracts of *Revisiting linearly extended discrete functions* and *Cycle structure of discrete functions extended through linear transformations* study linear-extension families. The latter is by Gravel, Panario and Hugo Teixeira and treats maps of the form $T(x+B^{\mathsf t}f(Ax))$. Full-text inspection of these two items remains unverified. [Revisiting linearly extended discrete functions](https://doi.org/10.1515/jmc-2024-0010) · [Cycle structure](https://doi.org/10.1016/j.ffa.2026.102878) · [Indexed abstract](https://openalex.org/W7167286434)
