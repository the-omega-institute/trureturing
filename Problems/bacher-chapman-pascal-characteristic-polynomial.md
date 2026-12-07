---
slug: bacher-chapman-pascal-characteristic-polynomial
bibkey: bacherchapman2004pascal
doi: 10.1016/j.ejc.2003.06.001
url: https://arxiv.org/abs/math/0212144v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/BinomialBases/PascalHadamardPositivityRefutation
---

# Bacher–Chapman Conjecture 1.6

## Problem

Write $P_n=(\binom{i+j}{i})_{0\le i,j<n}$ and $\chi_n(t)=\det(tI_n-P_n)$.
For each integer $k\ge0$, Roland Bacher and Robin Chapman ask for one monic
polynomial $c_k\in\mathbb Z[t]$ of degree $4k$ with $c_k(t)=t^{4k}c_k(t^{-1})$.
For every prime $p$ and every power $q$ of $p$ with $2k\le q$, this same
polynomial must satisfy

$$
\chi_{q+k}(t)\equiv
(t^2+t+1)^{(q-\epsilon(q))/3-k}(t-1)^{(q+2\epsilon(q))/3-k}c_k(t)\pmod p,
$$

where $\epsilon(q)\in\{-1,0,1\}$ represents $q$ modulo $3$. The displayed
identity uses $\mathbb F_p(t)$ when an exponent is negative. [Conjecture 1.6, version 2, printed page 4](https://arxiv.org/pdf/math/0212144v2#page=4)

## Motivation

Proposition 1.2 gives the two basic factors at size $q$. Conjecture 1.6 asks
whether a single integral correction accounts for the offset $k$ in every
characteristic. The linked Pascal Hadamard result concerns determinants of
minors in the same symmetric Pascal family. [Proposition 1.2, printed page 2](https://arxiv.org/pdf/math/0212144v2#page=2)

## Gap

The paper gives a separate formula for $q-k$ in Theorem 1.3. The bounded
literature and repository searches recorded in the preregistration located
neither a published proof of the full $q+k$ assertion nor an exact formal
counterpart. [Preregistration #37119](https://github.com/the-omega-institute/trureturing/issues/37119)

## Route

The integral witness is

$$
c_k(t)=\det\big((t^4-2t)I_k+(1-2t^3)P_k\big).
$$

Frobenius identifies the four blocks of $P_{q+k}$ modulo $p$. At size $q$,
the action on powers of $t$ gives $P_q^3=I_q$ and a vanishing leading
$k$-by-$k$ corner of $P_q^2$ when $2k\le q$. Block multiplication cancels
one off-diagonal block and gives

$$
(t^3-1)^k\chi_{q+k}(t)=\chi_q(t)\,\overline{c_k}(t)
\qquad\text{in }\mathbb F_p[t].
$$

For the size-$q$ factorization, the signed homogeneous action is triangular
in a translated basis over the complex numbers. Its cubic-root diagonal
gives linear and quadratic factors over the integers. Reduction gives the
factorization in every characteristic. The leading matrix coefficient of
the witness is the identity. The triangular Pascal factorization and
alternating-sign conjugation of the inverse shift show that exchanging the
two scalar polynomials in the witness preserves its determinant. Degree-four
reversal exchanges those polynomials.

## Falsifier

An admissible $(p,q,k)$ for which the cleared identity fails would disprove
the displayed witness. An offset $k$ for which no single monic reciprocal
integral polynomial of degree $4k$ works at every admissible prime power
would disprove the conjecture.

## Evidence

The Lean declaration `D5/S3/Combinatorics/BinomialBases/BacherChapman.result`
gives the explicit integral witness, the reflection law in degree $4k$,
the cleared polynomial identity and the signed-exponent identity in
$\mathbb F_p(t)$. [Literature note](../Library/QuadraticForms/bacherchapman2004pascal.md)

## Triage

- **Proved in Lean.** The decisive step is block elimination using $P_q^3=I_q$
  and the vanishing corner of $P_q^2$. It leaves a correction matrix built
  entirely from $P_k$, which makes the witness independent of both $p$ and $q$.
- **Proved in Lean.** The cleared identity covers all $2k\le q$ and gives
  the printed formula even when an exponent is negative. The cancellation
  applies in characteristic $3$, where $t^2+t+1=(t-1)^2$. The formal statement
  also permits $q=p^0=1$, which forces $k=0$ and gives $c_0=1$.
- **Consequence by direct reduction.** In characteristic $3$ the witness
  matrix becomes $(t+1)^3(tI_k+P_k)$. Taking its determinant gives the
  correction in the paper's Conjecture 1.7 and supplies the correction
  factor used in the displayed $3^e+k$ branch. The $3^e-k$ branch uses the
  paper's separate Theorem 1.3. [Conjecture 1.7, printed page 4](https://arxiv.org/pdf/math/0212144v2#page=4)

## ASSUMED-UNVERIFIED

The bounded search leaves worldwide priority unverified. The module proves
the $q+k$ conjecture and includes the size-$q$ factorization. Its Lean
statement leaves the characteristic-$3$ correction above as a prose
consequence and does not address Conjecture 1.8.
