---
slug: arslan-ince-2025-nice-gluing-gamma-rectangularity
bibkey: arslanince2025completeintersection
doi: 10.1080/00927872.2025.2583313
url: https://arxiv.org/abs/2611.40032v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/NumericalSemigroups/ArslanInceNiceGluing.question_2_7
---

# Nice gluing and gamma-rectangular Apéry sets

## Problem

Arslan–İnce, Question 2.7, printed p. 4

> Let \(S_1 = \langle n_1, n_2, \ldots, n_l \rangle\) be a numerical semigroup having a \(\gamma\)-rectangular Apéry set. Let \(S_2 = \mathbb N\). Does the nice gluing \(S\) of the semigroups \(S_1\) and \(S_2\) given by \(S = \langle qn_1, \ldots, qn_l, p\rangle\) with \(p = a_1 n_1 + \cdots + a_l n_l\) and \(q \le a_1 + \cdots + a_l\) have a \(\gamma\)-rectangular Apéry set?

Here \(\mathbb N\) is the additive monoid of nonnegative integers. Nice gluing includes \(\gcd(p,q)=1\) and the side conditions of Definitions 2.1 and 2.2. [Accepted manuscript v1, pp. 2 and 4](https://arxiv.org/pdf/2611.40032v1#page=4)

## Motivation

The question asks if one can drop the condition \(p\notin\operatorname{Ap}(S_1)\) for gamma-rectangularity. Theorem 2.9 treats a two-generator base. [Accepted manuscript v1, pp. 4–5](https://arxiv.org/pdf/2611.40032v1#page=4)

## Gap

The Apéry decomposition and the order of each normal form follow from the earlier theory of specific gluings. An equality of orders leaves open whether there are two maximal coefficient vectors at a pure old multiple. Principal numerical duplication gives a gamma-rectangular equivalence under its additional hypotheses. Şahin's local standard-basis method gives a route to the forward implication after passage to the Artinian reduction. [Jafari–Zarzuela, Propositions 3.8 and 3.12](https://arxiv.org/pdf/1303.3789v1) · [D’Anna–Jafari–Strazzanti, Proposition 3.12](https://arxiv.org/pdf/1803.08302v1) · [Şahin, Propositions 2.4 and 3.1](https://doi.org/10.37236/580) · [D’Anna–Micale–Sammartano, Remarks 1.3 and 3.9](https://arxiv.org/pdf/1111.1294v5)

## Route

For \(q\ge2\), the scaled generators and \(p\) form the minimal family and have multiplicity \(qm\). The normal form \(qu+rp\) with \(0\le r<q\) identifies the glued Apéry set with the \(q\) residue translates of the old Apéry set. At a pure old multiple, a vector with new coefficient \(kq\) expands to \(c+ka\). Equality of lengths and uniqueness of the old maximal vector force \(a\) onto a single old coordinate whenever \(k>0\). The tie \(q=\sum_i a_i\) would then imply \(p=qn_i\), which coprimality excludes. Thus all old gamma exponents are preserved. For \(p\), the admissible exponents are exactly the \(h<q\). The gamma box has the same translate decomposition as the Apéry set. Equality ascends by taking the union and descends by restricting to residue zero. For \(q=1\), the glued semigroup equals the base and its original minimal family is used.

## Falsifier

An admissible gluing with exactly one of the base and the glued Apéry sets gamma-rectangular would refute the equivalence.

## Evidence

The Lean theorem proves the equivalence for arbitrary finite minimal generator families. Its implication from the base to the glued semigroup answers Question 2.7, with the printed generators indexed by the finite family and the gluing coefficients supplied by Definitions 2.1 and 2.2. It uses \(0<q\), a length witness and coprimality. For \(q\ge2\), positivity of \(p\), its exclusion from the generator list of \(\mathbb N_0\), and disjointness of the two generator blocks follow from the hypotheses. The printed exclusion \(q\notin\{n_i\}\) is unnecessary for the equivalence. If the printed gluing convention allows \(q=1\), the identity case supplies the answer.

## Triage

Preservation and reflection both hold. The old gamma exponents agree individually and the new exponent is \(q-1\) when \(q\ge2\). The uniqueness argument concerns pure vectors. At \(T=\langle6,7,15\rangle,\ q=3,\ p=29\), for example, \(87\) has the distinct maximal representations \(3\cdot29\) and \(2\cdot21+45\), while its old normal-form component \(29\) has a unique maximal representation.

## ASSUMED-UNVERIFIED

The bounded literature and citation audit found no explicit all-\(q\) settlement. Its OpenAlex lookup reported a second indexed citation whose citing work could not be retrieved. The overlap with principal numerical duplication and the standard-basis route to preservation limit the priority claim.
