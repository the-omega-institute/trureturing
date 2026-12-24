---
slug: kumar-2020-gaussian-binomial-combinatorial-proof
bibkey: kumar2020pbinomial
doi: 10.48550/arXiv.1912.10725
url: https://arxiv.org/abs/1912.10725v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/KumarEquationOneFive.result
---

# A purely combinatorial proof of Kumar's equation (1.5)

## Problem

Kumar's Theorem 1.10 states (1.5) for $0\le k\le n$, with Gaussian binomials evaluated at a prime $p$. The paragraph following the examples on p. 6 identifies a purely combinatorial proof as missing. Such a proof can exhibit a weight-preserving correspondence between diagrams in the $(n-k)\times k$ rectangle and the summands indexed by partitions of $n+1$ with first part $s=k+1$. At each adjacent pair $(c,d)$ one decorates the partition by a diagram in the $(c-d)\times(s-c)$ rectangle. [Definition 1.6](https://arxiv.org/pdf/1912.10725v2#page=3) · [Theorem 1.10](https://arxiv.org/pdf/1912.10725v2#page=5) · [Proof-method question](https://arxiv.org/pdf/1912.10725v2#page=6) · [#44066](https://github.com/the-omega-institute/trureturing/issues/44066)

## Motivation

Kumar's paper proves (1.5) by counting finite abelian groups. A weight-preserving bijection accounts for coefficients by matching individual diagrams and explains the factor at each adjacent pair, including the last positive part followed by zero. [Kumar's proof](https://arxiv.org/pdf/1912.10725v2#page=15)

## Gap

Schilling and Warnaar's (2.9), Lemma 2.2 and §3.3 already imply the polynomial equality in the specialization $L=s e_N$, $N\ge\max(1,n-k)$. Their proof of Lemma 2.2 uses recurrences. The present construction supplies the object-by-object transformation between the rectangle and Kumar's decorated summands. [Supernomial formula](https://arxiv.org/pdf/q-alg/9701007v2#page=4) · [Symmetry](https://arxiv.org/pdf/q-alg/9701007v2#page=6) · [Durfee rectangles](https://arxiv.org/pdf/q-alg/9701007v2#page=17)

## Route

Start with the empty upper $s\times 0$ diagram and the input rectangle as the lower diagram. At current part $c$ and positive remaining sum $r'$, the bottom-up Durfee cut determines $1\le d\le\min(c,r')$. The cut removes a core of area $(r'-d)(c-d)$ from the upper rows of the lower diagram. Regroup two of the resulting rectangles by reading the same three-letter word via two binary interleavings. This preserves the sum of the two areas. The next state has part $d$ and remainder $r'-d$. The transition adds the decoration's area and the offset $(s-c)d$. At zero remainder the entire upper diagram becomes the terminal decoration. The inverse undoes the tail, then decodes the interleaving and glues the cut.

For each fixed partition the weights factor. The $(c-d)\times(s-c)$ rectangle contributes ${s-d\brack s-c}_q$, and the offset contributes $q^{(s-c)d}$. Beyond the terminal pair, $(0,0)$ contributes a factor of one. Summing over the finite set of partitions gives the polynomial identity. Evaluate at a prime in $ℚ$, where the factors of the denominator in Definition 1.6 are nonzero.

## Falsifier

A failure of either inverse law on an admitted diagram or decorated partition, a mismatch between the area and the sum of the decoration areas and offsets, or an omitted factor for the final pair would invalidate this construction. The boundary cases $n=k$ and $k=0$ are included. For $n=2,k=1$ the partition $(2,1)$ has terminal rectangle $1\times1$ and that decoration contributes both weights $0$ and $1$.

## Evidence

The Lean declaration `result` gives the equivalence, its pointwise weight law, and the product-quotient identity in $ℚ$ for every prime. The weight law for its chosen equivalence is used to derive the polynomial identity before evaluation. [Lean result](../D5/S3/Combinatorics/Partitions/KumarEquationOneFive.lean)

## Triage

- **Proved.** For every $0\le k\le n$, the bottom-up cut and area-preserving three-letter regrouping give an invertible correspondence with the decorated partitions. The step accounts for the offset $(s-c)d$ and recurses on a smaller remainder. The zero-remainder upper rectangle contributes the final decoration, so the same argument covers $n=k$ and $k=0$.
- **Proved.** The pointwise area law yields coefficient-wise equality over $\mathbb Z[q]$. The quotient formula follows at every rational $q>1$, since its denominator factors are nonzero there. The public result specializes this evaluation to every prime $p$ as in Kumar's Theorem 1.10.
- **Proved scope.** This settles the proof-method request on p. 6. Equation (1.5) now has a direct combinatorial derivation independent of the subgroup counts from Theorem Ω and Theorem 1.13 used in Kumar's proof. [Kumar, pp. 6–7](https://arxiv.org/pdf/1912.10725v2#page=6)
- **Unresolved here.** Question 1.15 asks for coefficient interpretations for the subgroup-chain polynomials of Theorem 1.14. The construction treats the decorated partitions of (1.5) and supplies no correspondence for those subgroup chains. [Kumar, p. 7](https://arxiv.org/pdf/1912.10725v2#page=7)

## ASSUMED-UNVERIFIED

Publication priority for this explicit rectangle-to-chain map remains unresolved. The cited Schilling–Warnaar specialization establishes priority for the polynomial identity. The bounded check leaves the earlier single-coordinate $q$-multinomial papers and the related lattice-path and rigged-configuration bijections without a verified identification with this map.
