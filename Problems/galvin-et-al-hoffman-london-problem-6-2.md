---
slug: galvin-et-al-hoffman-london-problem-6-2
bibkey: galvin2025hoffmanlondon
doi: 10.48550/arXiv.2512.23828
url: https://arxiv.org/abs/2512.23828v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.hChromatic
---

# Galvin et al., Problem 6.2

## Problem

Does there exist a target graph $H$ and integers $\alpha<\beta$ such that

$$
\operatorname{hom}(P_\alpha,H)>\min_{T\in\mathcal T_\alpha}\operatorname{hom}(T,H),
\qquad
\operatorname{hom}(P_n,H)=\min_{T\in\mathcal T_n}\operatorname{hom}(T,H)
\quad\text{for every }n\ge\beta?
$$

Here $P_n$ is the path on $n$ vertices and $\mathcal T_n$ is the family of trees of order $n$. The formal witness is finite and loopless, so it is a target under the paper's convention, which permits loops. [Problem 6.2, PDF p. 30](https://arxiv.org/pdf/2512.23828v1#page=30) · [Library note](../Library/TriangleFreeGraphs/galvin2025hoffmanlondon.md)

## Motivation

Graph homomorphism counts record how a source graph maps into a chosen target. The fixed-source $H$-chromatic labeling sum enriches these counts by recording preimage multiplicities. Here the target is fixed and the comparison varies the source over trees of a given order. [Fixed-source labeling sum](../Blueprint/D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.md)

## Gap

Theorem 4.6 gives a target with strict path minimization at every order for which a nonpath tree exists. Problem 6.2 asks whether a single target can have both a strict violation at one order and eventual minimization. [Theorem 4.6, PDF p. 16](https://arxiv.org/pdf/2512.23828v1#page=16)

## Route

Let $B$ be the rooted tree with successive branching numbers 27, 9 and 81, and put $t=39908=2|V(B)|$. Take the union of $5t^7$ disjoint copies of $B$ and the independent $t$-blowup of $P_4$. At order seven, the path has $1334066t^7$ more homomorphisms than the tree obtained by attaching a leaf to the third vertex of $P_6$. At order $n\ge115$, the increase from even one extra map into $P_4$ is $t^n$, which exceeds the entire contribution of the copies of $B$ for the source path. The strict four-vertex case of Theorem 4.6 supplies this extra map for each nonpath tree.

## Falsifier

The proposed witness fails if the displayed seven-vertex competitor does not beat the path or if any tree of order at least 115 has fewer maps into the same target than the path of its order.

## Evidence

The Lean theorem `problem62` supplies the target and thresholds $\alpha=7$ and $\beta=115$. Its universal inequality compares the path with every tree on `Fin n`. Every tree of order $n$ can be relabeled on `Fin n`, and the path is itself one of the trees compared. [Lean source](../D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.md)

## Triage

Theorem. The construction gives a strict small-order violation and the universal eventual bound for one finite target. [Issue #45990](https://github.com/the-omega-institute/trureturing/issues/45990)

## ASSUMED-UNVERIFIED

Historical priority beyond the cited sources and optimality of the cutoff 115 are unverified.
