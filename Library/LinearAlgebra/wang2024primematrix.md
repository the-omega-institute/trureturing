---
bibkey: wang2024primematrix
authors: Haoming Wang
year: 2024
title: Factorization of a prime matrix in even blocks
doi: 10.48550/arXiv.2408.00627
url: https://arxiv.org/abs/2408.00627v1
claim: "Conjecture 5.3 asserts that every square matrix of even order greater than two is a sum of two orthogonal quasi-prime matrices."
strata_touched: []
license: citation-only
triage: anchor
---

# Haoming Wang's orthogonal quasi-prime decomposition

## Locator

Haoming Wang, *Factorization of a prime matrix in even blocks*, arXiv:2408.00627v1, submitted 1 August 2024. Printed p. 8 is PDF page 8. Section 5 there gives Definition 5.1, both inverse identities, Definition 5.2, both orthogonality equations, and Conjecture 5.3. Theorem 5.7 and its proposed proof appear on printed and PDF p. 9. The v1 PDF has SHA-256 `1eb7b2e557b8e67e2fc314f7880b5c2677da88fada9dbc5863f5240efec7ba28`. [Version history](https://arxiv.org/abs/2408.00627v1) · [arXiv DOI](https://doi.org/10.48550/arXiv.2408.00627) · [Printed p. 8](https://arxiv.org/pdf/2408.00627v1#page=8) · [Printed p. 9](https://arxiv.org/pdf/2408.00627v1#page=9)

Definition 5.1 tests primality of the smaller dimension. The inverse paragraph uses the square witness $B$ of size $m$ in $BA=[I_m\ 0]$ for $m\le n$, and the square witness $C$ of size $n$ in $AC=\begin{pmatrix}I_n\\0\end{pmatrix}$ for $n\le m$. The identity blocks use the leading coordinates. The phrase “there exists only one-side inverse” gives the exclusive condition. Definition 5.2 applies both predicates to both rectangular factors. Orthogonality requires $XY^*=0$ and $X^*Y=0$. Section 5 leaves the field implicit. The two customary scalar readings use transpose over $\mathbb R$ and conjugate transpose over $\mathbb C$. [Definitions and statement](https://arxiv.org/pdf/2408.00627v1#page=8)

## Mathematical reading

For even $n>2$, semi-primality forces the inner dimension $k$ of each product to be prime and strictly less than $n$. The printed identities force the product to consist of an invertible leading $k\times k$ block with zeros elsewhere. The two leading blocks of any putative pair overlap in at least one coordinate. Compressing either adjoint product to the two blocks gives the common-coordinate matrix multiplied by invertible matrices on both sides. Each compression has positive rank. This proves that no target admits the literal decomposition at any allowed order, over any commutative field with involution. The dossier gives the written proof, including the registered $E_{11}$ counterexample. The external standalone Lean file in the PR body checks the all-orders obstruction and includes the order-four $E_{11}$ case. [Problem dossier](../../Problems/haoming-wang-2024-quasi-prime-conjecture-5-3.md) · [Standalone Lean source and replay](https://github.com/the-omega-institute/trureturing/pull/37276)

Theorem 5.7 invokes two invertible diagonal blocks after (5.2). A rank-one target has at most one positive singular value. In the full-rank test $I_4$ with the partition $2+2$, the ordinary inverses of the second singular blocks do not yield the leading-coordinate equations. With ordinary rectangular inverses over $\mathbb R$ or $\mathbb C$, the corresponding criterion is a sum of two primes for the rank of the target. This yields the ambient-order Goldbach condition for invertible targets under those changed definitions. The literal matrix refutation leaves binary Goldbach undecided by this argument. [Theorem 5.7](https://arxiv.org/pdf/2408.00627v1#page=9) · [Binary Goldbach statement](https://mathworld.wolfram.com/GoldbachConjecture.html)

## Attribution and bibliographic coverage

The public candidate record is issue #37238, opened by GitHub user loning on 1 December 2026. The independent verification registration on that issue records the real rank-one witness and states that the candidate already existed. Guoqing Wang's Conjecture 5.3 in arXiv:2509.18724v1 is about semigroup-ring invariants and has a separate repository record. [Original issue](https://github.com/the-omega-institute/trureturing/issues/37238) · [Dated registration](https://github.com/the-omega-institute/trureturing/issues/37238#issuecomment-7303029187) · [Separate issue #23871](https://github.com/the-omega-institute/trureturing/issues/23871)

The arXiv history lists v1 with no journal reference. DataCite identifies a preprint with no related identifier or publication container, OpenAlex lists the submitted arXiv version, and the Crossref title query returned no exact match among 50 works. The independent source review also located a zbMATH preprint record. A journal edition remains unverified. [arXiv history](https://arxiv.org/abs/2408.00627) · [DataCite](https://api.datacite.org/dois/10.48550/arXiv.2408.00627) · [OpenAlex](https://api.openalex.org/works/W4401307499) · [Crossref query](https://api.crossref.org/works?query.title=Factorization%20of%20a%20prime%20matrix%20in%20even%20blocks&rows=50) · [zbMATH](https://zbmath.org/902534534)

Wang's reference [3] is Yves Baudelaire Fomatati's 2022 work on tensor products of matrix factorizations. Fomatati's 2025 article studies tensor products of polynomial matrix factorizations. Philippe Audit's 2025 preprint factors integers using matrices of digit strings. The independent review examined the indexed title and references for Fomatati (2025) and the full text and references for Audit. These comparisons supplied no treatment of Wang's Section 5. [Fomatati (2022)](https://doi.org/10.1016/j.jalgebra.2022.05.034) · [Fomatati (2025)](https://doi.org/10.1080/00927872.2025.2459861) · [Audit (2025)](https://hal.science/hal-05315036/document)

The independent review found empty citation lists in Semantic Scholar and OpenCitations. OpenAlex reports one citing work in aggregate, but its citing-work query returned HTTP 429. The identity and relevance of that work remain unverified. The reviewed sources contained no prior full refutation, and priority remains unverified. [OpenAlex citing works](https://api.openalex.org/works?filter=cites%3AW4401307499) · [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2408.00627/citations) · [OpenCitations](https://opencitations.net/index/api/v2/citations/doi:10.48550/arXiv.2408.00627)
