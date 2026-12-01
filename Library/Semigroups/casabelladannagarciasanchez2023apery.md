---
bibkey: casabelladannagarciasanchez2023apery
authors: Laura Casabella, Marco D’Anna, and Pedro A. García-Sánchez
year: 2023
title: "Apéry Sets and the Ideal Class Monoid of a Numerical Semigroup"
doi: 10.1007/s00009-023-02550-8
url: https://arxiv.org/abs/2302.09647v2
claim: "Question 6.4 asks whether the lengths of factorizations of a fixed normalized ideal into irreducible ideals form an interval."
strata_touched:
  - D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation
license: citation-only
triage: anchor
---

# The interval question for normalized ideals

## Verified locator

The locators use arXiv:2302.09647v2, dated 22 February 2023. Section 2 starts
on p. 2, the definition of the normalized ideal monoid is in Section 3 on
p. 4, Lemma 5.4 is on p. 13, the definition of factorization length follows
Proposition 5.6 on p. 14, and Question 6.4 is on p. 19.
[Versioned abstract](https://arxiv.org/abs/2302.09647v2) ·
[Question 6.4](https://arxiv.org/pdf/2302.09647v2#page=19)

The journal article appeared online on 21 November 2023 in *Mediterranean
Journal of Mathematics*, volume 21, article 7 (2024). The publisher's
version also labels the interval question as Question 6.4.
[Journal article](https://doi.org/10.1007/s00009-023-02550-8)

## Statement and scope

Section 2 takes a numerical semigroup \(S\) to be an additive submonoid of
the nonnegative integers with finite complement. In Section 3, the monoid
\(\mathcal I_0(S)\) consists of subsets \(I\) of the nonnegative integers with
\(\min I=0\) and \(I+S\subseteq I\). Since \(0\in S\), the latter condition is
equivalent to \(I+S=I\). Its operation is Minkowski addition and its unit is
\(S\). [Sections 2–3](https://arxiv.org/pdf/2302.09647v2#page=2)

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
[Question 6.4](https://arxiv.org/pdf/2302.09647v2#page=19)
