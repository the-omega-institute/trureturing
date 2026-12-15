---
slug: dailly-lehtila-2025-subdivided-star-reconstruction
bibkey: daillylehtila2025subgraphcompositions
doi: null
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_compositionMultiset_injective
url: https://arxiv.org/pdf/2504.00169v1
---

# Dailly–Lehtilä's §6 ordinary reconstruction question

## Problem

Antoine Dailly and Tuomo Lehtilä ask in §6, p. 28, “is any other subdivided star $S_{1,k,\ell}$ with $k>1$ (sum)-reconstructable when $\ell$ can be large?” The resolution recorded here concerns ordinary reconstruction. Fix $k=4$. For every natural $m$ and every finite alphabet, the full composition multiset determines each label on the fixed spider with $\ell=20m+7$. These lengths are unbounded. Pointwise equality gives the label-preserving identity isomorphism in Definition 2. [Preregistration #44587](https://github.com/the-omega-institute/trureturing/issues/44587) · [Literature note](../Library/Combinatorics/daillylehtila2025subgraphcompositions.md)

## Motivation

Definition 1 records the multiset $M(G)$ of symbol counts on nonempty connected induced vertex sets, with one occurrence per set. Its order-$t$ vector $S_t(G)$ sums the symbol counts on sets of size $t$. The printed sum $S(G)=\sum_{t=1}^{|V(G)|}S_t(G)$ retains one vector, and Definition 2 uses it for sum-reconstructability. Theorem 21 concerns $S_{1,1,\ell}$ and its proof calls the separate vectors by order. [Definitions 1–2, p. 3, and Theorem 21 and its proof, pp. 11–13](https://arxiv.org/pdf/2504.00169v1)

## Gap

The paper asks for unbounded lengths with $k>1$. The ordinary multiset and the family of individual queries both determine the labels on the witness family with $k=4$. Summing those queries across orders can erase the distinction between nonisomorphic labelings on the same spider.

## Route

The graph has $\ell+6$ vertices. Equality of all order queries gives one signed connected-set incidence kernel vector per symbol by subtracting the two label indicators. The full, all-but-one and order-two queries give the total, leaf sum and degree-weighted sum and force the center coordinate to vanish. At $N=\ell+1=20m+8$, three polynomial remainders force the five short-arm weights to be $(-e,-e,2e,-2e,e)$. The third weight of the four-vertex arm belongs to $\{-1,0,1\}$, so $e=0$. Polynomial cancellation then gives zero on the long arm.

The size of a composition is the sum of its symbol counts. Filtering the full multiset by this size and summing the filtered counts recovers each $S_t$, including multiplicities. The order-query theorem gives the ordinary reconstruction result. [Incidence formulas](../D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.lean) · [Polynomial kernel](../D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel.lean) · [Order queries](../D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.lean)

## Falsifier

Two different labelings on any $S_{1,4,20m+7}$ with identical full composition multisets would falsify the ordinary theorem on its fixed carrier. An equal family of individual order vectors for two different labelings would falsify the query theorem.

## Evidence

Lean checked `dailly_compositionMultiset_injective` for every $m\ge0$ and every finite alphabet, and `dailly_sumComposition_injective` for every $m\ge0$ and every symbol type. The ordinary theorem is the sole member of the typed Proved resolution claim for this dossier. Lean also checked `dailly_literal_collision` and `dailly_literal_no_label_iso` for every $m\ge1$. The axiom closures of all 36 explicitly authored public declarations in the four modules are contained in `Classical.choice`, `Quot.sound` and `propext`. [Ordinary and aggregate Lean source](../D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.lean) · [LiteralSum Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.md)

Both injectivity endpoints have validated source-equivalence escape registrations. Fifteen further theorem registrations are open under §3.9. [Registration follow-up #44600](https://github.com/the-omega-institute/trureturing/issues/44600)

## Triage

Tier 1. For every $m\ge1$, put the single $A$ at distance $1$ or $\ell-10$ along the long arm and label all other vertices $B$. The $A$-count at distance $p$ is $(p+10)(\ell-p+1)$, giving $11\ell$ for both placements. The graph fixes the total of both coordinates, so the $B$-counts agree as well. The two labelings are nonisomorphic. This is an obstruction to the printed aggregate on the same $k=4$ family. The aggregate at $m=0$ and the classification of other arm lengths remain outside the release scope.

## ASSUMED-UNVERIFIED

The preregistration reports searches by arXiv identifier, author pair and reconstruction terminology with no matching resolution in the results it checked. Independent publication priority remains unverified. The cited statement and the distinction among the observations use the versioned arXiv text. [Literature scope in #44587](https://github.com/the-omega-institute/trureturing/issues/44587) · [arXiv v1](https://arxiv.org/pdf/2504.00169v1)
