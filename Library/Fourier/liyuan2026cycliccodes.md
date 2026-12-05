---
bibkey: liyuan2026cycliccodes
authors: Yangcheng Li and Pingzhi Yuan
year: 2026
title: "Cyclic Codes and Cyclically Covering Subspaces over Finite Fields"
doi: 10.48550/arXiv.2607.02239
url: https://arxiv.org/abs/2607.02239v1
claim: "Conjecture 4.2 characterizes ternary cyclic codes without full-weight words by their DFT support under the prime-length and odd-order hypotheses."
strata_touched:
  - D5/S3/Arith/Coding/LiYuanConjecture42Refutation
license: citation-only
triage: anchor
---

# Li and Yuan on ternary cyclic codes

## Verified locator

DOI: 10.48550/arXiv.2607.02239

Source: https://arxiv.org/abs/2607.02239v1

ArXiv v1 supplies the wording and numbering used here. Springer published
the article in *Designs, Codes and Cryptography* 94, article 214 (2026), DOI
10.1007/s10623-026-01956-1. The public journal record supplies the publication
metadata. The journal conjecture wording and numbering remain unverified.
[arXiv record](https://arxiv.org/abs/2607.02239) ·
[Springer record](https://doi.org/10.1007/s10623-026-01956-1)

Section 3 defines the positive-exponent DFT of a length-$n$ word by
$\widehat{x}(k)=\sum_{j=0}^{n-1}x_j\omega^{jk}$, using a primitive $n$th root
in $\mathbb F_{q^{\operatorname{ord}_n(q)}}$. The support of a word is the set
of indices with nonzero transformed coefficient. The support of a code is the
union of those sets over its words. A full-weight word has Hamming weight $n$.

In §4, printed p. 20, take $q=3$, $n>3$ prime and $f=\operatorname{ord}_n(3)$
odd. There are $r=(n-1)/f$ nonzero ternary cyclotomic cosets. When the DFT support
of a cyclic code is a union of $t$ distinct nonzero cosets, Conjecture 4.2 says
that the code has no full-weight word if and only if zero is outside its DFT
support and $t\le r/2$. [Pinned page](https://arxiv.org/pdf/2607.02239v1#page=20)

The length-431 code in the linked dossier contradicts the implication from
the support conditions to the absence of full-weight words.
[Problem dossier](../../Problems/li-yuan-2026-ternary-cyclic-code-conjecture-4-2.md)
