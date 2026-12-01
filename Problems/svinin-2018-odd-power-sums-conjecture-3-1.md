---
slug: svinin-2018-odd-power-sums-conjecture-3-1
bibkey: svinin2018conjectures
doi: 10.1080/10586458.2017.1306815
url: https://arxiv.org/abs/1610.05387v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Algebraic/SvininDiscretePolynomialIdentity.result
---

# Svinin's odd-power sums

## Problem

Fix positive integers $n,j$ and an integer $k\ge 0$. Let
$`B_{j,jn}=\{(\lambda_1,\ldots,\lambda_j)\in\mathbb Z^j:1\le\lambda_1\le\cdots\le\lambda_j\le jn\}`$.
For $r\ge 1$, put $Q(z)=z+\cdots+z^n$ and
$C_{r,a}(n)=[z^{r+a}]Q(z)^r$. Equation (2.1) defines these
coefficients for $0\le a\le r(n-1)$. Hence the sum $s_{k,r}(n)$ of
Section 2 is $\sum_{a=0}^{r(n-1)}C_{r,a}(n)(r+a)^{2k+1}$.
Conjecture 3.1 equates $\widetilde S_{k,j}(n)$ and $S_{k,j}(n)$
in (3.2). Expanding (3.1) and the coefficients gives

```math
\sum_{\lambda\in B_{j,jn}}\sum_{i=1}^j(\lambda_i-(i-1)n)^{2k+1}
=\sum_{q=0}^{j-1}\binom{j(n+1)}{q}
\sum_{(a_1,\ldots,a_{j-q})\in\{1,\ldots,n\}^{j-q}}
(a_1+\cdots+a_{j-q})^{2k+1}.
```

The shifted bases are integers, and the inner sum on the right is over
ordered tuples. Each term of $Q^r$ is obtained by choosing one entry in
each of its $r$ factors, so the coefficient of $z^{r+a}$ counts exactly
the ordered tuples of total $r+a$. [arXiv v2, Eq. (2.1), p. 2](https://arxiv.org/pdf/1610.05387v2#page=2) · [Eq. (3.1), p. 3](https://arxiv.org/pdf/1610.05387v2#page=3) · [Conjecture 3.1, Eq. (3.2), p. 4](https://arxiv.org/pdf/1610.05387v2#page=4) · [Journal article](https://doi.org/10.1080/10586458.2017.1306815)

## Motivation

The identity compares the signed multiplicities of shifted weak tuples
with a weighted ordered-tuple count. The frozen Svinin discrete-polynomial
identity provides a related example of weak and strict tuple indexing and
a signed convolution. Its summands are products of lattice weights for
a different source equation. [Related declaration](../D5/S1/Recurrence/Algebraic/SvininDiscretePolynomialIdentity.lean)

## Gap

Svinin gives the $j=1$ case directly and proves $j=2$ in Section 3. For
arbitrary $j$, the proof must account for both signs of the shifted bases,
the inclusive upper bound $jn$, and the binomial top $j(n+1)$. Svinin
and Svinina restate the conjecture in Eq. (25) of their 2019 Russian
paper and identify the same two known lengths. [arXiv v2, Section 3](https://arxiv.org/html/1610.05387v2#S3) · [Russian paper, Eq. (25)](https://m.mathnet.ru/ivm9490)

## Route

### Reflection and marked subsets

Work in $\mathcal L=\mathbb Z[z,z^{-1}]$. Set $d=n+1$, $L=jd-1$,
$R=Q(z^{-1})$, $H(w)=\sum_{q=0}^{j-1}\binom{L+1}{q}w^{j-q}$ and
$T(z)=\sum_{\lambda\in B_{j,jn}}\sum_{i=1}^j z^{\lambda_i-(i-1)n}$.
The reversed complement $\lambda_s^*=jn+1-\lambda_{j+1-s}$ is again
weakly increasing in $[1,jn]$. Sending $i$ to $j+1-i$ makes this
map an involution on marked tuples. It sends an exponent
$t=\lambda_i-(i-1)n$ to $jn+1-\lambda_i-(j-i)n=d-t$. Thus

$$
T(z)=z^dT(z^{-1}),\qquad T(z)-T(z^{-1})=(1-z^{-d})T(z).
$$

Put $b_i=\lambda_i+i-1$. These coordinates are strictly increasing
in $[1,L]$. Conversely, the $`i`$th element of any $j$-subset of $[1,L]$
satisfies $i\le b_i\le L-(j-i)$, so $\lambda_i=b_i-i+1$ lies in
$[1,jn]$. The differences $b_{i+1}-b_i\ge 1$ make the inverse
tuple weakly increasing. A mark at $b=b_i$ has exponent $b-d(i-1)$.
Each other position below $b$ contributes a factor $uz^{-d}$ if
selected, and each other position above $b$ contributes $u$.
Taking the coefficient of $u^{j-1}$ selects the other $j-1$ elements.
With $A=z(1+uz^{-d})$, $B=1+u$ and
$G=\sum_{b=1}^L A^{b-1}B^{L-b}$, this gives

$$
T(z)=[u^{j-1}]\sum_{b=1}^L z^b(1+uz^{-d})^{b-1}(1+u)^{L-b}
=z[u^{j-1}]G.
$$

### Coefficient extraction

Multiplying the finite sum by $A-B$ gives $(A-B)G=A^L-B^L$ by
telescoping. The finite geometric sum $R=z^{-1}+\cdots+z^{-n}$ gives
$A-B=(z-1)(1-uR)$ and $z(1-z^{-d})=(z-1)(1+R)$. Substituting these
identities and cancelling $z-1$ in the integral domain $\mathcal L[u]$
yields

$$
z(1-z^{-d})(1-uR)G=(1+R)(A^L-B^L).
$$

The finite sum $\sum_{e=0}^{j-1}u^eR^e$ is an inverse of $1-uR$
modulo $u^j$, since their product is $1-u^jR^j$. Multiplying by this
inverse, taking $[u^{j-1}]$, and expanding $A^L$ and $B^L$ gives

$$
T(z)-T(z^{-1})
=(1+R)\sum_{q=0}^{j-1}\binom Lq R^{j-1-q}\bigl(z^{L-dq}-1\bigr).
$$

For the terms with $z^{L-dq}$, write $L-dq=d(j-1-q)+d-1$.
Using $Q=z^dR$ and $z^{d-1}(1+R)=1+Q$ gives

$$
T(z)-T(z^{-1})
=(1+Q)\sum_{q=0}^{j-1}\binom Lq Q^{j-1-q}
-(1+R)\sum_{q=0}^{j-1}\binom Lq R^{j-1-q}.
$$

For either argument $w$, Pascal's identity gives

$$
(1+w)\sum_{q=0}^{j-1}\binom Lq w^{j-1-q}
=\binom L{j-1}+H(w).
$$

The constant term is $\binom L{j-1}$ and the coefficient of
$w^{j-q}$ is $\binom Lq+\binom L{q-1}=\binom{L+1}q$, with
$\binom L{-1}=0$. Subtracting cancels the constants and proves
$T(z)-T(z^{-1})=H(Q)-H(R)$.

### Signed multiplicities and odd weights

Let $t_m=[z^m]T(z)$. All powers in $H(Q)$ have positive exponents and
all in $H(R)$ have negative exponents because $j-q\ge 1$. Therefore,
for each integer $m\ge 1$,

```math
t_m-t_{-m}
=\sum_{q=0}^{j-1}\binom{j(n+1)}q
\#\{(a_1,\ldots,a_{j-q})\in\{1,\ldots,n\}^{j-q}:\textstyle\sum_\ell a_\ell=m\}.
```

These differences vanish above $jn$. To see positivity for
$1\le m\le jn$, take $r=\lceil m/n\rceil$, so $1\le r\le j$ and
$r\le m\le rn$. Starting with $r$ ones, distribute $m-r$ among the
entries with capacity $n-1$ per entry. The term with $q=j-r$ then
contributes positively, and every other term is nonnegative.

For any abelian group and any function $f$ from $\mathbb Z$ to that
group satisfying $f(0)=0$ and $f(-m)=-f(m)$, pair the negative and
positive exponents in the shifted tuple sum. The result is
$\sum_{m\ge 1}(t_m-t_{-m})f(m)$, using integer coefficients as
repeated addition and additive inverses. The coefficient formula
turns this into the weighted sum of $f(a_1+\cdots+a_{j-q})$ over
ordered tuples. Taking $f(m)=m^{2k+1}$ gives the conjecture, including
$k=0$, with integer powers at negative bases.

The condition at zero is needed for general abelian groups. For
$n=1,j=2$ the shifted polynomial is $1+4z+z^2$, whereas
$H(Q)=4z+z^2$. The map to $\mathbb Z/2\mathbb Z$ taking value $1$
only at zero satisfies $f(-m)=-f(m)$ and distinguishes the two sums.

## Falsifier

A discrepancy in the two displayed sums for any positive $n,j$ and
any $k\ge 0$ would falsify (3.2). A discrepancy in the signed coefficient
formula at any positive $m$ would falsify the stronger multiplicity
statement.

## Evidence

The derivation above establishes the signed Laurent identity and the
original equation for the full source domain. A scoped Lean 4.35.0
scratch run with pinned Mathlib also checked Eq. (3.2) end to end,
including the weak-tuple and coefficient-defined sums with the source
indices exposed. The written odd-function extension covers arbitrary
abelian groups with the stated hypotheses. [Plan #37617](https://github.com/the-omega-institute/trureturing/issues/37617) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/37617#issuecomment-7312708872)

## Triage

Theorem-level statement. The signed coefficient identity also proves
the odd-function extension with $f(0)=0$. The frozen motivation
declaration concerns Svinin's separate discrete-polynomial identity.

## ASSUMED-UNVERIFIED

Publication priority remains unresolved. The subscription article
*Generalization of the Power Sum Arising in the Theory of Integrable
Hierarchies* and its Russian original were unavailable in full text
in the source review. Their treatment of (3.2) remains unverified.
[Subscription article](https://doi.org/10.1007/s10958-019-04299-6) · [Literature note](../Library/RecurrenceComposition/svinin2018conjectures.md)
