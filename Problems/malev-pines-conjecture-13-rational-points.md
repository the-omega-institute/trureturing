---
slug: malev-pines-conjecture-13-rational-points
bibkey: malevpines2020rps
doi: 10.22405/2226-8383-2020-21-4-129-139
url: https://arxiv.org/abs/2006.04517v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.result
---

# Malev–Pines Conjecture 13 on rational points

## Problem

> Any homogeneous polynomial in one variable with nonzero sum of coefficients, has a Zariski dense image set.

Section 2 takes the coefficient field to be arbitrary and defines the image
by evaluation on the algebra over that field. The deduction on the next page
specifies the target algebra. The printed statement is Conjecture 13 in the
preprint and Conjecture 3 in the journal edition. [Preprint, §7, pp. 9–10](https://arxiv.org/pdf/2006.04517v1#page=9) · [Journal, §7, pp. 136–137](https://www.chebsbornik.ru/jour/article/download/891/721)

| Source clause | Lean |
| --- | --- |
| Arbitrary field | `F : Type` with `Field F` |
| RPS algebra with basis `(1,P,R,S)` | `Points F = Fin 4 → F`, `basisVector`, `basisProduct`, `product` |
| Unary bracketed polynomial of a common degree | `BracketedPolynomial F`, `Homogeneous p d` |
| Nonzero sum of coefficients | `coefficientSum p ≠ 0` |
| Rational-point image | `Set.range (evaluate p)` |
| Zariski density | `Dense` in `rationalZariski F` |

The bracketed trees give representatives for the commutative monomials.
Interchanging the two children at any node preserves degree and evaluation.
Collecting coefficients of equivalent trees preserves their sum and the
polynomial evaluation. The counterexample uses the single tree `mul var var`.
Its degree is positive, so the convention for constant monomials has no
bearing on the refutation.

## Motivation

Trace sends the square map to scalar squaring. Over a finite field this can
constrain the rational-point image inside a proper polynomial zero set.

## Gap

A point missing from a polynomial image does not suffice for a nondensity
proof. The separator must vanish on the whole image and take a nonzero value
at a rational point in the ambient algebra.

## Route

Take the field `ZMod 7` and the monomial `(XX)` with coefficient one. The
basis product is commutative, the unit is the first basis vector, and the
mixed products satisfy \(PR=P\), \(PS=S\), and \(RS=R\). All four basis
vectors are idempotent. The coordinate formula is bilinear and gives
\((PR)S=S\) and \(P(RS)=P\).

The coordinate sum \(\tau\) is multiplicative. Consequently the trace of a
square is one of \(0,1,2,4\) in \(\mathbb F_7\), and
\(Q(z)=\tau(z)^4-\tau(z)\) vanishes on every square. Its value at \(3R\) is
\(3^4-3=1\) in the field. A point maps to the prime ideal given by the kernel
of evaluation. The preimage of each spectrum zero locus is exactly the
corresponding rational common zero set. The closure of the image therefore
lies inside the proper closed set \(V(Q)\).

## Evidence

The literal rational-point negation is the declaration
`D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.result` of
type `¬ claim`. The field has characteristic seven and its element two has
order three. Thus the example also satisfies the characteristic and
cube-root conditions used in §6. [Preregistered scope and source audit](https://github.com/the-omega-institute/trureturing/issues/37305) · [Library locator](../Library/Algebra/malevpines2020rps.md)

## Falsifier

A nonzero value of \(Q\) on one square over \(\mathbb F_7\) would falsify the
proposed inclusion in \(V(Q)\). A zero value at \(3R\) would invalidate the
chosen witness to properness.

## Triage

### What the settlement shows

The proved result
`D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.result`
refutes the unrestricted assertion about rational-point evaluations.
The geometric interpretation behaves differently for this square map.
Over \(K=\overline{\mathbb F}_7\), translation by the unit gives
\((1+h)^2-1=2h+h^2\). For any nonzero polynomial in four coordinates, the
lowest nonzero homogeneous part of its pullback by \(h\mapsto 2h+h^2\) is
that same part evaluated at \(2h\), hence is nonzero. Since \(K\) is
infinite, such a pullback cannot vanish on all of \(K^4\). Translating
back proves geometric density for this example. This scope check is a
mathematical argument in the dossier. The Lean result concerns the
rational-point claim.

The rational-point witness contributes no refutation of Conjecture 14
(journal Conjecture 4). That statement requires closure under degree-th
roots, and three has no square root in the witness field. The result leaves
the general infinite-field and geometric versions of Conjecture 13 open.

## ASSUMED-UNVERIFIED

Authorial intent between the literal rational-point reading and an implicit
infinite-field or geometric convention is unresolved. The bounded literature
search in the issue supplies no claim of priority. [Source scope and related work](https://github.com/the-omega-institute/trureturing/issues/37305)
