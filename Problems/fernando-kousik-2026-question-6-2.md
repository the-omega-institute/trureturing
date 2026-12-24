---
slug: fernando-kousik-2026-question-6-2
bibkey: fernandokousik2026tracepolynomials
doi: 10.48550/arXiv.2606.01037
url: https://arxiv.org/abs/2606.01037v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.result
---

# Fernando–Kousik Question 6.2

## Problem

For $q=4$ and an integer $e>2$, let
$n=1+4^{e-2}+4^{e-1}+2\cdot4^e$ and
$S_j(X)=\sum_{i=0}^{j-1}X^{4^i}$. Question 6.2 asks for which $e$ the
displayed polynomial
$$
g_{n,4}(X)=S_{e-1}(X)S_e(X)+S_2(X)^{4^{e-2}}S_{e-1}(X)+S_e(X)^2
$$
permutes $\mathbb F_{4^e}$. For every $e>2$ and every field $K$ of
cardinality $4^e$, evaluation of this polynomial on $K$ is bijective
if and only if $e=3$.
[Question 6.2, p. 17](https://arxiv.org/pdf/2606.01037v1#page=17)

## Motivation

Table 1 records $(n,e;q)=(149,3;4)$ as desirable. Its stated coverage
also excludes the triples in this family at $e=4,5,6$, whose base-four
digit weight is five. Calderini's odd-degree spectrum gives a related
use of trace conditions to analyze fibers in characteristic two.
[Appendix, pp. 19–21](https://arxiv.org/pdf/2606.01037v1#page=19)

## Gap

The question asks for one criterion valid for every $e>2$. The
classification establishes bijectivity in degree three and a collision
in each other allowed degree.

## Route

Write $T=\operatorname{Tr}_{K/\mathbb F_4}$ and set
$z=x^{4^{e-2}}$. Then $T(z)=T(x)=S_e(x)$,
$S_{e-1}(x)=T(z)+z^4$, and $S_2(x)^{4^{e-2}}=z+z^4$. Substitution
and cancellation in characteristic two give
$$
g_{n,4}(x)=F(z),\qquad F(z)=zT(z)+z^5+z^8.
$$
The substitution is a field automorphism, so it preserves bijectivity
and transfers collisions back to the displayed evaluation.

For even $e$, $T(1)=0$, and the original inputs $0$ and $1$ both
evaluate to zero. At $e=3$, $F(z)=z^2+z^8+z^{17}$. The polynomial
$$
I(Y)=Y^2+Y^8+Y^{14}+Y^{20}+Y^{26}+Y^{32}+Y^{35}+Y^{41}+Y^{44}
$$
satisfies $I(F(X))\equiv X\pmod{X^{64}+X}$ over $\mathbb F_2$.
This left inverse gives injectivity, hence bijectivity on a field
of order $64$.

For $e=5,7,9$, the following certificates give distinct inputs
and their common image under $F$. Each hexadecimal mask encodes a
binary polynomial with bit $i$ giving the coefficient of $X^i$.
The moduli are irreducible over $\mathbb F_2$.

| $e$ | Modulus | First input | Second input | Common image |
| --- | --- | --- | --- | --- |
| 5 | $X^{10}+X^3+1$ | 0x42 | 0x68 | 0x251 |
| 7 | $X^{14}+X^5+1$ | 0x52 | 0x60 | 0x28ce |
| 9 | $X^{18}+X^3+1$ | 0x2d | 0x8b | 0x3fe68 |

Field isomorphisms preserve $F$, so the certificates apply to
every field of the given order.

For $e\ge11$, set $Q=4^e$, $P(X)=X^9+X^6$, and
$R(X)=X^{13}+X^{10}+X^7$. Write
$\tau=\operatorname{Tr}_{K/\mathbb F_2}$ and $\Phi(x)=x^2$.
For $\lambda,\mu\in\mathbb F_4$, consider the sum
$$
S_{\lambda,\mu}=\sum_{x\in K}(-1)^{\tau(\lambda P(x)+\mu R(x))}.
$$
Since $\tau\circ\Phi=\tau$, one can move powers of $\Phi$ from a
monomial to its coefficient by applying the inverse Frobenius to the
coefficient. For $\mu=0$ and $\lambda\ne0$, the phase is therefore
quadratic with monomials of exponents $3,5,9$ and a nonzero
coefficient of $X^9$.

For any such quadratic phase $\psi$, allowing an affine summand,
its polar form is $\tau(xL(y))$, with
$$
L(y)=\sum_{i=1}^3\bigl(c_i y^{2^i}+\Phi^{-i}(c_i y)\bigr),
\qquad c_3\ne0.
$$
The absolute trace is nonzero because its defining polynomial has
degree $Q/2<Q$. Multiplication by a nonzero field element is a
bijection, so the trace pairing is nondegenerate and the radical
is $\ker L$.
Raising $L(y)$ to the eighth power gives a polynomial of degree
$64$ with leading coefficient $c_3^8$, so the radical contains at
most $64$ elements. Squaring the sign sum and grouping input pairs
by their difference $a$ gives
$$
\left|\sum_{x\in K}(-1)^{\psi(x)}\right|^2
 =\sum_{a\in K}(-1)^{\psi(a)+\psi(0)}
     \sum_{x\in K}(-1)^{\tau(xL(a))}.
$$
The inner sum is $Q$ on the radical and zero elsewhere. The
absolute value of the original sum is at most $8\sqrt Q$.

For $\mu\ne0$, the phase before differencing has odd exponents
$13,7,5,9,3$ after the same Frobenius normalization. At any
$a\ne0$, taking the difference between the phase at $x+a$ and at
$x$ leaves a quadratic phase up to affine terms. The terms whose
exponents are neither zero nor powers of two in the differences
of $X^{13}$ and $X^7$ are, respectively,
$$
aX^{12}+a^4X^9+a^8X^5,\qquad aX^6+a^2X^5+a^4X^3.
$$
Inside the trace the exponents $12$ and $6$ reduce to $3$, leaving
the nonzero coefficient $\mu a^4$ at $X^9$. Thus each nonzero difference has
a sign sum bounded by $8\sqrt Q$. Squaring the original sum and
including the $a=0$ term gives
$$
|S_{\lambda,\mu}|^2\le Q+8(Q-1)\sqrt Q\le 9Q^{3/2}.
$$
Write $\tau_4=\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}$, so
$\tau=\tau_4\circ T$. For the number $N$ of $b$ with $T(P(b))=1$
and $T(R(b))=0$, additive character orthogonality gives
$$
16N=\sum_{\lambda,\mu\in\mathbb F_4}
  (-1)^{\tau_4(\lambda)}S_{\lambda,\mu}
 \ge Q-24\sqrt Q-36Q^{3/4}.
$$
The three terms with $\mu=0$ and $\lambda\ne0$ contribute the
first error bound, and the twelve terms with $\mu\ne0$ contribute
the second. For $e\ge11$, $Q^{1/4}>40$, so the right-hand side is
positive.

For odd $e\ge11$, take such a $b$ and put $d=b^4+b$ and $u=1+d^3$.
If $d=0$, then $b\in\mathbb F_4$ and $P(b)=0$, which contradicts
$T(P(b))=1$. Frobenius invariance gives $T(d)=0$,
$T(u)=T(1)+T(P(b))=0$, and $T(b^4u)=T(R(b))=0$. Indeed,
in $d^3$ the terms $b^{12}$ and $b^3$ have equal trace, and
in $b^4u$ the terms $b^4$ and $b^{16}$ have equal trace.
Set $y=\sum_{j=0}^{(e-1)/2}u^{4^{2j}}$. The sum telescopes to give
$y^4+y=u$, and $T(dy)=T(b^4(y^4+y))=0$. Thus $dy$ and $dy+d$
have trace zero. Their $F$ values differ by
$d^5(y^4+y+1)+d^8=0$, since $y^4+y+1=d^3$.

## Falsifier

A collision at $e=3$ or bijective evaluation at any integer $e>3$
would falsify the criterion. A coefficient or exponent mismatch
would invalidate the identification with the display in Question 6.2.

## Evidence

The canonical Lean theorem
`D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree.displayed_bijective_iff`
assumes $2<e$ and `Fintype.card K = 4 ^ e` for a field $K$. Its conclusion is
`Function.Bijective (displayedPolynomial K e).eval ↔ e = 3`.
The validated scratch proof used the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`. The module's selectors are
`displayedPolynomial` and `displayed_bijective_iff`.

## Triage

`theorem`. The equivalence resolves Question 6.2 over its full
stated range.

## ASSUMED-UNVERIFIED

The bounded search of arXiv, OpenAlex, and Zenodo as of 15 December 2026
found no public proof of the full degree-three equivalence. Fernando–Hou
had already recorded the positive case $(n,e;q)=(149,3;4)$ in Table 1
of their 2015 preprint. Publication priority for the uniform exclusion of
odd $e\ge7$ remains unverified beyond the search.
[Fernando–Hou, Table 1](https://arxiv.org/pdf/1503.03162)

DeepMind's Lean formalization verifies the trace reduction and expresses
the $n=149$ specialization as an equivalence to a polynomial permutation
test. The all-degree classification is outside the scope of those results.
He's cited results address Questions 6.1, 6.3, 6.4 and 3.7.
[DeepMind Lean source](https://github.com/google-deepmind/formal-papers-2026/blob/main/arxiv/2606.01037/Papers/arxiv_2606_01037/OpenQuestions.lean#L975)
[He preprint](https://doi.org/10.5281/zenodo.24669699)
