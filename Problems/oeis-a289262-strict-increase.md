---
slug: oeis-a289262-strict-increase
bibkey: kimberling2017a289262
doi: null
url: https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A289/A289262.seq
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.result
---

# Strict increase of Kimberling's A289262

## Problem

Clark Kimberling's OEIS entry A289262 was published July 14, 2017. The pinned
record is revision 23, with the header `Nov 23 2024 05:44:28`. Its NAME and
COMMENT fields read:

> Coefficients in the expansion of 1/([r]-[2r]x+[3r]x^2-...); [ ]=floor, r=11/7.
>
> Conjecture: the sequence is strictly increasing.

The OEIS offset is `0,2`, so the first term is the coefficient of degree zero.
Set $c_n=\lfloor 11(n+1)/7\rfloor$ and $F=\sum_{n\ge0}(-1)^n c_n X^n$ in
$\mathbb Z[[X]]$. The claim gives a unique $A$ in $\mathbb Z[[X]]$ such that
$AF=1$ and proves $[X^n]A<[X^{n+1}]A$ for every $n\in\mathbb N$.
[Source and license](../Library/RecurrenceAlgebraic/kimberling2017a289262.md)

## Motivation

The conjecture asks for an all-index inequality for the reciprocal of the
literal floor series. The offset includes the first adjacent pair, and the
unit constant coefficient ensures the reciprocal is well defined over the
integers.

## Gap

Barker's rational generating function and the listed recurrence describe the
sequence. The proof obligation is to derive strict increase from the original
floor series. The searches recorded in the preregistration found no exact
answer in the inspected sources. [Preregistration #35629](https://github.com/the-omega-institute/trureturing/issues/35629)

## Route

The shift $c_{n+7}=c_n+11$ reverses the signs. With
$P=1-3X+4X^2-6X^3+7X^4-9X^5+11X^6$ and $S=\sum_{n\ge0}(-X)^n$,
this gives $F=P-X^7(F+11S)$. The identity $(1+X)S=1$ clears the
series denominator to give

$$
D=(1+X)(1+X^7)F=1-2X+X^2-2X^3+X^4-2X^5+2X^6.
$$

Since $AF=1$, the product $DA$ is $1+X+X^7+X^8$. Write $a_n=[X^n]A$.
For $n\ge9$, coefficient comparison gives

$$
a_n-a_{n-1}=(a_{n-1}-a_{n-2})+a_{n-3}+(a_{n-3}-a_{n-4})
  +2(a_{n-5}-a_{n-6}).
$$

The coefficient equations at degrees zero through eight supply the initial
positivity and adjacent comparisons. Strong induction then proves both
properties at all indices. The unit constant coefficient produces the inverse.
If $AF=BF=1$, commutativity gives $B=B(AF)=A(BF)=A$.

## Falsifier

An adjacent pair of coefficients of the original reciprocal with
$a_{n+1}\le a_n$ would refute the conjecture. A failure of the cleared
identity would invalidate this proof route.

## Evidence

The frozen result is
`D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.result`.
The axiom closure is `Classical.choice`, `Quot.sound`, and `propext`.
The original denominator and exact claim appear in the corresponding Blueprint.
The compiled Reg mirror has a `declared_validated` binding for the two
coefficient occurrences at $n$ and $n+1$ in `claim`. The continuation is unknown.

## Triage

Theorem. The proof settles the complete COMMENT in the pinned OEIS entry.
Existence and uniqueness supply the formal interpretation of its reciprocal.

### What the settlement shows

- **Proved.** `KimberlingA289262StrictIncrease.result` gives strict increase
  at every natural index. Its private helper `coefficients_increase` also
  proves positivity for every coefficient of any integer series $A$ with
  $AF=1$.
- **Proved scope.** The recurrence argument applies to the displayed product
  identity $DA=1+X+X^7+X^8$ over integer formal power series. The source
  derivation of that identity uses $r=11/7$.
- **Open here.** Strict increase for other slopes and asymptotic estimates
  for this sequence are outside the proved statement.

The pinned NAME, COMMENT and FORMULA fields give no further claim conditional
on strict increase. Barker's known generating function is recovered by the
cleared identity.

## ASSUMED-UNVERIFIED

The pinned source and the searches in #35629 give a bounded literature
reading. Publication priority and the existence of proofs outside those
searches remain unverified.
