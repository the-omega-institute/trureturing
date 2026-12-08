---
bibkey: lazorec2026setequations
authors: Mihai-Silviu Lazorec
year: 2026
title: A set theoretic version of equations on groups
doi: 10.1007/s13366-026-00844-y
url: https://arxiv.org/abs/2603.27026v1
claim: The second open problem of Section 2 defines class D by the divisibility of attainable set-image counts and asks which finite groups belong to it.
strata_touched:
  - D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup
license: CC-BY-4.0
triage: anchor
---

# A set theoretic version of equations on groups

## Verified locator

The version of record gives the second “Open problem” in Section 2, equation
(12), immediately after Theorem 2.6 and the dihedral group of order eight
counterexample. The same question appears on printed page 5 of arXiv v1.
[Version of record](https://doi.org/10.1007/s13366-026-00844-y) ·
[Equation (12)](https://link.springer.com/article/10.1007/s13366-026-00844-y#Equ12) ·
[arXiv v1](https://arxiv.org/abs/2603.27026v1) ·
[arXiv v1, p. 5](https://arxiv.org/pdf/2603.27026v1#page=5)

The question asks for all finite groups $G$ such that
$\lvert N_{n,L}\rvert\mid\lvert\mathcal P^*(G)\rvert^{\lvert L\rvert}$
for every positive exponent $n$ and nonempty subset $L\subseteq G$ with
$\lvert N_{n,L}\rvert>0$. Here $N_{n,L}$ consists of the subsets whose
pointwise $n$th-power image is exactly $L$, and $\mathcal P^*(G)$ consists
of the nonempty subsets of $G$. Theorem 2.6 proves finite abelian inclusion.
Lemma 2.1(iv) counts nonempty choices in the fibers when the power map is
a homomorphism. The discussion after equation (12) uses Mersenne divisibility
for the identity target in finite $p$-groups. The linked Lean classification
treats finite groups with cyclic Sylow subgroups.
