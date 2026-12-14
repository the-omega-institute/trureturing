---
bibkey: inoue2026haartype
authors: Takao Inoué
year: 2026
title: Haar-Type Measures on Topological Quasigroups and Kunen’s Theorem
doi: 10.48550/arXiv.2603.06174
url: https://arxiv.org/abs/2603.06174v2
claim: Conjecture 1 asserts that the left modular cocycle of a quasi-invariant regular Borel measure is identically one under identity (N1).
strata_touched:
  - D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation
license: citation-only
triage: anchor
---

# Haar-Type Measures on Topological Quasigroups and Kunen’s Theorem

## Verified locator

Conjecture 1 appears in §11 of arXiv:2603.06174v2. [DOI 10.48550/arXiv.2603.06174](https://doi.org/10.48550/arXiv.2603.06174) ·
[Version 2](https://arxiv.org/abs/2603.06174v2)

## Source statements

The v2 text defines a topological quasigroup by unique left and right
division and continuity of multiplication and both divisions (Definitions
1 and 2, p. 4). Section 3 gives (N1) as $((xy)z)y=x(y(zy))$ for all three
inputs. [Definitions 1 and 2](https://arxiv.org/pdf/2603.06174v2#page=4) ·
[Identity (N1)](https://arxiv.org/pdf/2603.06174v2#page=5)

Under Definition 4, left quasi-invariance means that a regular Borel measure
has $(L_a)_*\mu=j(a)\mu$ with $j(a)>0$ for each $a$. Pushforward uses the
inverse image, so mass at a target singleton comes from the corresponding
preimage singleton. Definition 5 adds $(R_a)_*\mu=\rho(a)\mu$ with positive
$\rho$. [Definition 4](https://arxiv.org/pdf/2603.06174v2#page=7) ·
[Definition 5](https://arxiv.org/pdf/2603.06174v2#page=8)

Conjecture 1 in §11, p. 16, asks for $j\equiv 1$ under (N1). Theorem 3 in
§12, p. 17, gives $j(xy)=j(x)j(y)$ when the nonzero regular Borel measure
has both pushforward laws. For ordinary left Haar measure on a group,
Remark 4 identifies the left scalar with one and discusses the classical
modular function on the right. [Conjecture 1](https://arxiv.org/pdf/2603.06174v2#page=16) ·
[Theorem 3](https://arxiv.org/pdf/2603.06174v2#page=17) ·
[Remark 4](https://arxiv.org/pdf/2603.06174v2#page=8)

## Counterexample from the affine group

Inoué’s §9 uses the group of orientation-preserving affine maps of the real
line with multiplication $(a,b)(c,d)=(ac,b+ad)$ for $a,c>0$. It is locally
compact and Hausdorff, its smooth group operations give both continuous
divisions, and associativity gives (N1). For its left Haar measure
$d\mu=a^{-2}\,da\,db$, §9.2 computes $(R_g)_*\mu=\alpha\mu$ for
$g=(\alpha,\beta)$. [§9, pp. 14–15](https://arxiv.org/html/2603.06174v2#S9)

Let $\iota(x)=x^{-1}$ and $\nu=\iota_*\mu$. Inversion is a homeomorphism,
so $\nu$ is a nonzero regular Borel measure. Since
$L_g\circ\iota=\iota\circ R_{g^{-1}}$, we get
$(L_g)_*\nu=\alpha^{-1}\nu$. Also
$R_g\circ\iota=\iota\circ L_{g^{-1}}$ gives $(R_g)_*\nu=\nu$ by left Haar
invariance. Thus $j((2,0))=1/2$ refutes Conjecture 1, and $\nu$ satisfies
both pushforward laws in Definition 5.
[§9.2](https://arxiv.org/html/2603.06174v2#S9.SS2) ·
[Conjecture 1](https://arxiv.org/pdf/2603.06174v2#page=16)

The Lean counterexample uses the discrete abelian group $(\mathbb Z,+)$.
Its weighted counting measure assigns mass $2^n$ to $\{n\}$ and has
equal left and right scalars $2^{-k}$ at translation by $k$.
[Lean source](../../D5/S3/Analysis/MeasureTheory/InoueModularCollapseRefutation.lean)
