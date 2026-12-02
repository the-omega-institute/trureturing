---
bibkey: casabelladannagarciasanchez2023apery
authors: Laura Casabella, Marco D’Anna, and Pedro A. García-Sánchez
year: 2023
title: "Apéry Sets and the Ideal Class Monoid of a Numerical Semigroup"
doi: 10.1007/s00009-023-02550-8
url: https://arxiv.org/abs/2302.09647v2
claim: "Question 6.3 asks for bounds on normalized-ideal inclusion width. Question 6.4 asks whether the factorization lengths of a fixed normalized ideal into irreducible ideals form an interval."
strata_touched:
  - D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation
license: citation-only
triage: anchor
---

# Inclusion width and factorization lengths of normalized ideals

## Verified locator

The locators use arXiv:2302.09647v2, dated 22 February 2023. Section 2 starts
on p. 2, the definition of the normalized ideal monoid is in Section 3 on
p. 4, Lemma 5.4 is on p. 13, the definition of factorization length follows
Proposition 5.6 on p. 14, and Questions 6.3 and 6.4 are on p. 19.
[Versioned abstract](https://arxiv.org/abs/2302.09647v2) ·
[Questions 6.3 and 6.4](https://arxiv.org/pdf/2302.09647v2#page=19)

The journal article appeared online on 21 November 2023 in *Mediterranean
Journal of Mathematics*, volume 21, article 7 (2024). Both questions retain
their numbering in the journal version.
[Journal article](https://doi.org/10.1007/s00009-023-02550-8)

## Statement and scope

Section 2 takes a numerical semigroup \(S\) to be an additive submonoid of
the nonnegative integers with finite complement. In Section 3, the monoid
\(\mathcal I_0(S)\) consists of subsets \(I\) of the nonnegative integers with
\(\min I=0\) and \(I+S\subseteq I\). Since \(0\in S\), the latter condition is
equivalent to \(I+S=I\). Its operation is Minkowski addition and its unit is
\(S\). [Sections 2–3](https://arxiv.org/pdf/2302.09647v2#page=2)

## Question 6.3 on inclusion width

“Are there better bounds for the width of the Hasse diagram with respect to
inclusion? What about a possible upper bound?” The poset is
$(\mathcal I_0(S),\subseteq)$. Proposition 3.4 uses antichains in the gap
poset to encode normalized ideals, and Proposition 3.8 uses subsets of the
gaps below the multiplicity $m$ to count ideals. Remark 4.1 states that
inclusion reverses the componentwise comparison of Apéry representatives.
Theorem 4.4 gives the constraints on ideal Kunz coordinates, Corollary 4.5
gives the cardinality bound and identifies the full-coordinate-box family,
and Remark 4.7 gives the genus as the sum of the semigroup coordinates.
[Propositions 3.4 and 3.8](https://arxiv.org/pdf/2302.09647v2#page=5) ·
[Remark 4.1 and Theorem 4.4 through Remark 4.7](https://arxiv.org/pdf/2302.09647v2#page=7) ·
[Question 6.3](https://arxiv.org/pdf/2302.09647v2#page=19)

Remark 4.19 gives lower estimates from the inclusion diagram. The $m-1$
ideals are the coatoms by Proposition 4.17(3). Proposition 4.17(4) counts
the atoms by the number of pseudo-Frobenius gaps. For genus $g>1$, the
pigeonhole estimate is $\lceil (|\mathcal I_0(S)|-2)/(g-1)\rceil$.
For $\langle5,11,17,18\rangle$, the example before Question 6.3 prints
$165/11=15$. The genus is $13$ and the ideal count is $167$, giving the
quotient $165/12$ and the integer lower estimate $14$.
[Proposition 4.17 and Remark 4.19](https://arxiv.org/pdf/2302.09647v2#page=11) ·
[Printed example](https://arxiv.org/pdf/2302.09647v2#page=19)

The dossier applies the middle-rank width theorem for products of chains
to the Apéry order comparison and optimizes the resulting coefficient at
fixed genus and multiplicity. The classical product result is due to
N. G. de Bruijn, Ca. van Ebbenhorst Tengbergen and D. Kruyswijk,
*On the set of divisors of a number*, *Nieuw Archief voor Wiskunde*, series 2,
23 (1951), 191–193, Theorems 1–2.
[Original scan](https://pure.tue.nl/ws/portalfiles/portal/4373475/597494.pdf) ·
[Question 6.3 dossier](../../Problems/casabella-danna-garcia-sanchez-ideal-width.md)

García-Sánchez’s *The isomorphism problem for ideal class monoids of
numerical semigroups* gives the inclusion cover criterion in Lemma 10 and
reconstructs the semigroup from the inclusion poset in Theorem 12. Bonzio
and García-Sánchez study the addition order in *The poset of normalized
ideals of numerical semigroups with multiplicity three*, Theorem 20, and
*When the poset of the ideal class monoid of a numerical semigroup is a
lattice*, Corollary 18. Remark 7 of the latter identifies the ordinary
semigroup’s inclusion poset as Boolean.
[García-Sánchez](https://arxiv.org/pdf/2311.15265v2) ·
[Multiplicity three](https://arxiv.org/pdf/2407.21697v1) ·
[Lattice paper](https://arxiv.org/pdf/2412.07281v1)

The fixed-genus, fixed-multiplicity width formula and the general Boolean
width bound were absent from the inspected follow-ups. Publication priority
remains unverified. The accessible record for Zhanhe Zhang’s *Davenport
Constants and Minimal Factorizations in Ideal Class Monoids of Numerical
Semigroups* concerns factorization invariants. The full manuscript was
unavailable.
[Authors’ companion bibliography](https://github.com/numerical-semigroups/ideal-class-monoid) ·
[Zhang’s manuscript record](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7429139)

## Question 6.4 on factorization lengths

The definition in Section 5 and Lemma 5.4 characterize an irreducible ideal
as a nonunit \(I\) having no decomposition \(I=J+K\) with \(J,K\) normalized
ideals each different from both \(S\) and \(I\). The paragraph after
Proposition 5.6 assigns length \(k\) to a sum of \(k\) irreducible ideals.
The definition permits repeated factors and gives a separate condition for
minimality. [Lemma 5.4 and factorization definition](https://arxiv.org/pdf/2302.09647v2#page=13)

Question 6.4 ends with “Is this set of lengths an interval?” Its Lean
translation asks for every numerical semigroup and each normalized ideal
whether every natural number between two attained lengths is also attained.
The earlier sentences ask about the number and lengths of factorizations.
[Question 6.4](https://arxiv.org/pdf/2302.09647v2#page=19) ·
[Repository treatment of Question 6.4](https://github.com/the-omega-institute/trureturing/pull/36893)
