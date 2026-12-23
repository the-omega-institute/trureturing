---
slug: chatterjee-sharma-tiwari-2025-quartic
bibkey: chatterjeesharmatiwari2025prescribed
doi: 10.48550/arXiv.2501.04999
url: https://arxiv.org/abs/2501.04999v3
triage: theorem
motivation_gids:
  - D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree.displayed_bijective_iff
---

# Chatterjee–Sharma–Tiwari's quartic coefficient question

## Problem

The first question in §5 of arXiv v3 asks whether $q^4\equiv1\pmod3$
and $q\equiv1\pmod4$ suffice for a degree-four 3-primitive 1-normal
polynomial over $\mathbb F_q$, with $q$ a prime power and the last two
coefficients prescribed. Section 4 states the prescription for every $a\in\mathbb F_q$ and $b\in\mathbb F_q^\times$.
In degree four it prescribes the coefficient of $X$ as $-a$ and the
constant coefficient as $b$.

A monic irreducible quartic with those coefficients and a 3-primitive
1-normal root gives an element $x\in\mathbb F_{q^4}^\times$ of order
$(q^4-1)/3$ whose four Frobenius conjugates span a three-dimensional
space over $\mathbb F_q$. The constant coefficient is $N(x)$ because
the degree is even. By Lemma 3.1 the linear coefficient is
$-N(x)\operatorname{Tr}(x^{-1})$, so $N(x)=b$ and
$\operatorname{Tr}(x^{-1})=a/b$, with both maps relative to $\mathbb F_q$.

Conversely, given an element with that order, span dimension, norm and
inverse trace, its degree over $\mathbb F_q$ divides four. Degrees one
and two would put all four conjugates in a subfield of dimension at
most two. Its minimal polynomial is therefore monic irreducible of
degree four, with linear coefficient $-b(a/b)=-a$ and constant
coefficient $b$. Its root has the required order and span dimension,
so this gives the prescribed 3-primitive 1-normal polynomial.
[§1](https://arxiv.org/pdf/2501.04999v3#page=1)
[Lemma 3.1](https://arxiv.org/pdf/2501.04999v3#page=5)
[§4](https://arxiv.org/pdf/2501.04999v3#page=11)
[§5](https://arxiv.org/pdf/2501.04999v3#page=17)

## Motivation

The frozen theorem `QuarticTraceDegreeThree.displayed_bijective_iff`
characterizes bijectivity of Fernando–Kousik's trace-polynomial family
over fields of order $4^e$ for $e>2$. Its proof uses Frobenius trace
identities to reduce polynomial evaluation. This question uses the same
passage from a relative trace to a Frobenius sum, here to test whether
a prescribed inverse trace can coexist with a prescribed norm and
multiplicative order.

## Gap

The congruences are the conditions proposed in v3, §5. Lemma 4.12
as printed allows arbitrary $a$, while both cases of its proof use
$\operatorname{Tr}(x^{-1})=0$. For the sufficiency question, $q=5$
satisfies $5^4\equiv1\pmod3$ and $5\equiv1\pmod4$ directly. The pair
$(0,3)$ requires order 208, inverse trace zero and norm 3.
[Lemma 4.12 and §5](https://arxiv.org/pdf/2501.04999v3#page=17)

The norm $3$ is attained by a 3-primitive element. If $g$ generates
$\mathbb F_{q^4}^\times$, then $N(g)=g^{(q^4-1)/(q-1)}$ generates
$\mathbb F_q^\times$. When $3\mid q^4-1$, a 3-primitive element is the
cube of such a generator, so its norm is the cube of a base-field
generator. The norm has order $(q-1)/\gcd(3,q-1)$ and is a nonsquare
for odd $q$. At $q=5$ the norm map sends generators to $2$ or $3$, and
cubing interchanges them. In particular, choosing $g$ with $N(g)=2$
gives $N(g^3)=3$ and $\operatorname{ord}(g^3)=208$.

The converse of Lemma 3.4 as printed in v3 would allow $b=1$ at $q=5$
because $w=\gcd(3,4)=1$ and every nonzero element is $1$-free.
The norm order here is four, which excludes $b=1$.
[Lemmas 3.3–3.4](https://arxiv.org/pdf/2501.04999v3#page=5)

## Route

For such an element $x$, let $z=x^{-4}$. The norm and order give
$z^{13}=3$ and $\operatorname{ord}(z)=52$. Since $z^{26}=-1$, the
inverse trace reduces to $z^5(1-z)=1+z$. Substituting into
$z^3(1+z)^2-3(1-z)^2$ makes it zero. In characteristic five the
expression factors as $(z+2)(z^4+z^2+1)$. The first factor gives
$z=3$, hence $z^4=1$. The second gives $z^6=1$. Both powers
contradict order 52.

## Falsifier

An element of order 208 in the field of order 625 with inverse trace
zero and norm 3 would falsify the obstruction. Such an element with
a dimension-three conjugate span would also defeat this choice of
coefficient pair as a counterexample.

## Evidence

The formal endpoint is
`D5/S3/Arith/FiniteFields/ChatterjeeSharmaTiwariQuarticRefutation.result`.
The seven irreducible quartics of the form $X^4+uX^3+vX^2+3$ have
root orders $16,48,48,624,624,624,624$ by independent finite arithmetic.
[Problem registration](https://github.com/the-omega-institute/trureturing/issues/45179)

## Triage

`theorem`. The claim concerns the first question of v3, §5, on degree four.

- **Proved.** The two proposed congruences allow a prescribed pair that
  cannot occur. At $(q,a,b)=(5,0,3)$, the order and norm fix
  $z^{13}=3$ and $\operatorname{ord}(z)=52$. The inverse-trace equation
  then forces an incompatible order before 1-normality enters. The
  same counterexample refutes sufficiency restricted to norms attained
  by 3-primitive elements.
- **Computed.** At $q=5$ and $a=0$, finite-field enumeration gives
  sixteen elements of order 208 with norm $2$, inverse trace zero and
  conjugate-span dimension three. For example, in
  $\mathbb F_5[T]/(T^4+3)$, the element $4+4T+T^3$ has these
  properties. Its minimal polynomial realizes $(a,b)=(0,2)$.
- **Unresolved by this result.** Which pairs of coefficients are
  jointly attainable in degree four? The second
  question of §5, in degrees five and six, is outside this refutation.
  The counterexample also leaves §4's results in degrees at least
  seven outside its scope. [§4](https://arxiv.org/pdf/2501.04999v3#page=11)
  [§5](https://arxiv.org/pdf/2501.04999v3#page=17)

## ASSUMED-UNVERIFIED

The live arXiv record lists v3 as the latest revision, dated 16 April
2025. The DOI resolves to arXiv. DataCite records version 3 and zero
citations, and the OpenAlex work record reports zero indexed citations.
A Crossref title search returned related works without an exact
journal match. Historical priority and any corrections or resolutions
outside the checked records remain unverified.
[arXiv history](https://arxiv.org/abs/2501.04999)
[DOI](https://doi.org/10.48550/arXiv.2501.04999)
[DataCite record](https://api.datacite.org/dois/10.48550/arXiv.2501.04999)
[OpenAlex work](https://openalex.org/W4406272256)
