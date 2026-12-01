---
slug: ehrenborg-happ-hedmark-hettle-2017-box-polynomial-root-bound
bibkey: ehrenborghapphedmarkhettle2017boxpolynomials
doi: 10.48550/arXiv.1708.09804
url: https://arxiv.org/abs/1708.09804v1
triage: theorem
motivation_gids:
  - D5/S3/Zeros/Convolution/EvenPolynomialRoots
---

# The root bound in Ehrenborg–Happ–Hedmark–Hettle Conjecture 9.7

## Problem

Richard Ehrenborg, Alex Happ, Dustin Hedmark and Cyrus Hettle (2017), *Box polynomials and the excedance matrix*, Conjecture 9.7, ask whether the imaginary parts of the roots of $B_{m,n}$ are $O(m\sqrt n)$. The uniform assertion requires a single $C>0$ such that $|\operatorname{Im}z|\le C m\sqrt n$ for every pair of positive integers $m,n$ and every complex root $z$. For nonnegative integers $m,n$, Definition 2.1 gives
$$
B_{m,n}(x)=\sum_{n\ge \lambda_1\ge\cdots\ge\lambda_m\ge0}
                  \prod_{j=1}^m(x+\lambda_j).
$$
An empty list contributes $1$. [Definition 2.1, p. 2](https://arxiv.org/pdf/1708.09804v1#page=2) · [Conjecture 9.7, p. 22](https://arxiv.org/pdf/1708.09804v1#page=22)

For $m,n\ge0$, the polynomial has degree $m$. Each root $z$ satisfies
$$
\operatorname{Re}z=-n/2,\qquad
(\operatorname{Im}z)^2\le \frac{nm(m-1)}{24}.
$$
The exact sum over the multiset of roots is
$$
\sum_{B_{m,n}(z)=0}(\operatorname{Im}z)^2=\frac{nm(m-1)}{12}.
$$
The inequality gives $C=1/\sqrt{24}$, since $m(m-1)\le m^2$ for $m\ge 1$. The root assertion is vacuous and the sum is empty for $m=0$. The squared bound holds for every root of the original box polynomial at every admissible pair of indices.

## Motivation

A coefficient of the centered polynomial gives the total squared distance of the roots from their common real coordinate. The conjugation symmetry then bounds an individual height using half that total. The frozen motivation module uses quadratic factorization to transport root geometry through polynomial substitution. [Frozen motivation](../D5/S3/Zeros/Convolution/EvenPolynomialRoots.lean)

## Gap

Theorem 7.6 gives $|\operatorname{Im}z|\le mn/\pi$. For $m,n>0$ its angle argument puts $\prod_j(z+\lambda_j)$ in an open half-plane when $\operatorname{Im}z\ge mn/\pi$. Indeed each factor's angle differs from $\pi/2$ by at most $\arctan(n/(2\operatorname{Im}z))<\pi/(2m)$. Conjugation excludes the negative endpoint as well. The estimate has ratio $\sqrt n/\pi$ to $m\sqrt n$. Theorem 7.7 and Proposition 7.8 bound $|z|$ by annulus radii that are asymptotically equivalent for fixed $m$. The conjecture asks for a uniform bound on the imaginary coordinate as both indices vary. [Theorems 7.6–7.7 and Proposition 7.8, pp. 17–18](https://arxiv.org/pdf/1708.09804v1#page=17)

## Route

### The source polynomial as a central difference

Let $E^a f(x)=f(x+a)$, $E=E^1$, $\Delta=E-I$, and $M_x f(x)=xf(x)$. Splitting the partition sum into $\lambda_m=0$ and $\lambda_m\ge1$ gives
$$
B_{m,n}(x)=x B_{m-1,n}(x)+B_{m,n-1}(x+1)\qquad(m,n\ge1).
$$
In the second summand, subtract $1$ from all the parts. The boundary values are $B_{m,0}(x)=x^m$ and $B_{0,n}(x)=1$.

Direct substitution gives $\Delta M_x=M_x\Delta+E$. Since $E$ commutes with $\Delta$, induction gives $\Delta^n M_x=M_x\Delta^n+nE\Delta^{n-1}$ for $n\ge1$. Apply this identity to $x^{m+n-1}$ and divide by $n!$. The polynomials $\Delta^n x^{m+n}/n!$ satisfy the displayed recurrence. On a polynomial of positive degree $d$, $\Delta$ lowers the degree by one and multiplies its leading coefficient by $d$, so $\Delta^n x^n=n!$, including $n=0$. The recurrence and both boundary values identify $\Delta^n x^{m+n}/n!$ with $B_{m,n}$ and give leading coefficient $\binom{m+n}{n}$. [Proposition 2.4, Lemma 2.5 and Theorem 2.6, pp. 3–4](https://arxiv.org/pdf/1708.09804v1#page=3)

Set $\delta=E^{1/2}-E^{-1/2}=E^{-1/2}\Delta$. The shifts commute, so the centered monic polynomial is
$$
P_{m,n}(x)=\frac{B_{m,n}(x-n/2)}{\binom{m+n}{n}}
          =\frac{m!}{(m+n)!}\delta^n x^{m+n}.
$$
Its roots correspond to $w=z+n/2$ with the same multiplicities and imaginary parts.

### The root line and the second coefficient

Suppose $f(w)=a\prod_{j=1}^d(w-it_j)$ has positive degree $d$, $a\ne0$, and $t_j\in\mathbb R$. Then
$$
|w+\tfrac12-it_j|^2-|w-\tfrac12-it_j|^2=2\operatorname{Re}w.
$$
If $\operatorname{Re}w\ne0$, every factor on the larger side is strictly larger in squared modulus and is positive. If a factor on the smaller side is zero its product vanishes. Otherwise the strict inequalities between positive factors multiply. In either case $f(w+1/2)$ and $f(w-1/2)$ have different moduli, so $\delta f(w)\ne0$. The leading term of $\delta f$ is $da\,x^{d-1}$. Starting with $x^{m+n}$, each of the $n$ differences has positive-degree input, so all roots of $P_{m,n}$ lie on the imaginary axis. This is the centered form of Theorem 7.1. [Theorem 7.1 and Corollary 7.2, p. 16](https://arxiv.org/pdf/1708.09804v1#page=16)

On a polynomial, Taylor expansion gives the finite-on-each-input operator series
$$
\delta=2\sinh(D/2)=D+\frac{D^3}{24}+\frac{D^5}{1920}+\cdots,\qquad D=\frac{d}{dx}.
$$
In $\delta^n$, the leading term is $D^n$, there is no term in $D^{n+1}$, and the coefficient at $D^{n+2}$ is $n/24$. For $n\ge1$, this coefficient comes from taking $D^3/24$ in one factor and $D$ in all others. For $n=0$, the operator is the identity. For $m\ge2$, it follows that
$$
[x^{m-1}]P_{m,n}=0,\qquad
[x^{m-2}]P_{m,n}
 =\frac{m!}{(m+n)!}\frac n{24}\frac{(m+n)!}{(m-2)!}
 =\frac{nm(m-1)}{24}.
$$

### The sum of squares and equality cases

The coefficients of $P_{m,n}$ are real. Its nonzero roots occur in conjugate pairs with equal multiplicity, so
$$
P_{m,n}(x)=x^r\prod_{j=1}^k(x^2+t_j^2),\qquad t_j>0,\qquad r+2k=m.
$$
The list of positive heights repeats each one according to its multiplicity. For $m\ge2$, the coefficient of $x^{m-2}$ is $\sum_j t_j^2$. Each squared height is a nonnegative summand and hence is at most the sum. Each pair contributes $2t_j^2$ to the full root sum, and the roots at zero contribute nothing. This proves both formulas.

For $m=0$, $B_{0,n}=1$. For $m=1$, $B_{1,n}=(n+1)(x+n/2)$. For $n=0$, $B_{m,0}=x^m$, with a root of multiplicity $m$ at zero if $m\ge1$. All three cases give a zero sum of squares. For $n>0$, Corollary 7.2 gives simple roots. The factorization proof allows any multiplicity and applies also at $n=0$. [Proposition 2.4, p. 3](https://arxiv.org/pdf/1708.09804v1#page=3) · [Corollary 7.2, p. 16](https://arxiv.org/pdf/1708.09804v1#page=16)

For $m=2$ and $m=3$ with $n>0$, there is exactly one nonzero pair, of height respectively $\sqrt{n/12}$ and $\sqrt{n/4}$. Both attain the squared bound. For $n>0$ and $m\ge4$, simplicity forces at least two nonzero pairs, so the squared bound is strict. When $n=1$, $(z+1)^{m+1}=z^{m+1}$ gives $z=1/(\zeta-1)$ for each nontrivial $(m+1)$-st root of unity $\zeta$. The largest absolute ordinate is $\tfrac12\cot(\pi/(m+1))\sim m/(2\pi)$. Thus a bound $C m^\alpha n^\beta$ uniform over positive indices requires $\alpha\ge1$ by $n=1$ and $\beta\ge\tfrac12$ by $m=2$. The optimal constant for $m\sqrt n$ remains undetermined here. [Example 7.3 and Table 2, pp. 16–17](https://arxiv.org/pdf/1708.09804v1#page=16)

## Falsifier

A root for any admissible $m,n$ with squared ordinate greater than $nm(m-1)/24$ would refute the individual bound. For the moment identity the test is the full multiset sum, including multiplicities.

## Evidence

[Library source record](../Library/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials.md)

### Lean evidence

A separate Codex implementation in Mathlib proves Conjecture 9.7 from the partition sum. Its `BoxRoot.partitionPolynomial_eq_box` identifies the source polynomial with the recurrence-defined polynomial. The same scratch development establishes the centered coefficients, root line and multiplicity-weighted second moment. `BoxRoot.partition_root_im_sq_le` gives the stated squared inequality for $m\ge1$, and `BoxRoot.partition_conjecture_9_7` gives the uniform estimate for the original partition polynomial. The checked axiom closure consists of `propext`, `Classical.choice` and `Quot.sound` under Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. These standalone declarations are outside the frozen registry.

### Earlier source and coefficient results

Hedmark's 2017 dissertation, *The Partition Lattice in Many Guises*, lists the same question as Conjecture 3.3.8, p. 62. It gives the forward difference formula in Theorem 3.1.4, the vertical line in Theorem 3.3.1, the $mn/\pi$ bound in Theorem 3.3.5, and the fixed-$m$ annulus asymptotics in Proposition 3.3.7. The dissertation record predates the August 2017 arXiv preprint. [Dissertation record](https://uknowledge.uky.edu/math_etds/48/) · [Archived full text](https://web.archive.org/web/20171011185520id_/http://uknowledge.uky.edu:80/cgi/viewcontent.cgi?article=1047&context=math_etds)

The root-line argument goes back to Pólya (1926) and Obreschkoff (1927), as credited in Theorem 7.1. Postnikov–Stanley (2000), published Lemma 9.13, treat $f(q-1)+u f(q)$ for $|u|=1$ and roots of $f$ on a vertical line. Katkova–Tyaglov–Vishnyakova (2019 preprint), Proposition 2.5, give simplicity and the same line for $\Delta^r x^s$ with $1\le r\le s-1$, which applies with $r=n$ and $s=m+n$ for $m,n\ge1$. Their Theorem 1.10 gives transverse strip control, and Theorem 1.7 gives a one-step allowance $\tfrac12\cot(\pi/d)$ for a centered half-step difference after rotating a degree-$d$ real-rooted input. The additive sum of those allowances for $d=m+1,\ldots,m+n$ has larger growth. [Ehrenborg et al., §7 and references](https://arxiv.org/pdf/1708.09804v1#page=16) · [Postnikov–Stanley, arXiv Lemma 9.12](https://arxiv.org/pdf/math/9712213) · [Published article](https://doi.org/10.1006/jcta.2000.3106) · [Katkova–Tyaglov–Vishnyakova](https://arxiv.org/pdf/1901.06398v1)

The centered exponential generating function for fixed $n$ is
$$
\sum_{m\ge0}P_{m,n}(x)\frac{u^m}{m!}
=e^{xu}\left(\frac{2\sinh(u/2)}{u}\right)^n .
$$
This follows by applying the normalized differences to the exponential series. Before centering the factor is $((e^u-1)/u)^n$, which identifies $B_{m,n}/\binom{m+n}{n}$ with the negative-order Nörlund polynomial $B_m^{(-n)}$ in the convention $e^{xu}(u/(e^u-1))^\alpha$. In the central factorial convention used by Qi and Taylor, $(2\sinh(u/2))^n/n!=\sum_{\ell\ge0}T(\ell,n)u^\ell/\ell!$. Multiplication by $e^{xu}$ gives
$$
[x^{m-j}]P_{m,n}=\binom mj\,\frac{T(n+j,n)}{\binom{n+j}{n}},\qquad 0\le j\le m .
$$
In particular $T(n+2,n)=n(n+1)(n+2)/24$. The source itself relates the center value to partitions into $n$ odd blocks. Its Proposition 4.3 counts those partitions by $2^m B_{m,n}(-n/2)$, with generating function $(\sinh u)^n/n!$. Rescaling $u$ by $1/2$ gives the central factorial convention above. These established coefficient identities, together with the vertical-line theorem and conjugate pairing, suffice for the two exact formulas above. [Ehrenborg et al., Proposition 4.3, p. 11](https://arxiv.org/pdf/1708.09804v1#page=11) · [Central factorial numbers survey](https://doi.org/10.1080/01630568908816313) · [Qi–Taylor, Eqs. (1.3)–(1.4) and Theorems 2.1–2.2](https://arxiv.org/pdf/2204.05612v4)

### Finite free convolution gives the conjectured scale

A general theorem of Marcus, Spielman and Srivastava, available in 2015, yields the stronger growth estimate $O(m+\sqrt{mn})$ after specializing it to this family. To see the specialization, write $Q_{m,n}(y)=i^{-m}P_{m,n}(iy)$, with real roots equal to the box-root ordinates, and $H(u)=2\sin(u/2)/u$, with $H(0)=1$. The generating function above rotated in $x$ and in its series variable gives $Q_{m,n}=H(D)^n y^m$. For $p=Q_{m,1}$, the symmetric finite free additive convolution of monic degree-$m$ polynomials multiplies their symbols in the representation $A(D)y^m$, where derivatives beyond degree $m$ vanish. Thus $Q_{m,n}$ is the $n$-fold convolution of $p$ for $n\ge1$. [Marcus–Spielman–Srivastava, 2015 v1 Theorems 1.1 and 1.7](https://arxiv.org/pdf/1504.00350v1) · [v2 Eq. (2) and Theorems 1.3, 1.11 and 4.3](https://arxiv.org/pdf/1504.00350v2) · [Published article](https://doi.org/10.1007/s00440-021-01105-w)

For $m\ge2,n\ge1$, the roots $r_j$ of $p$ are symmetric, of radius $R=\tfrac12\cot(\pi/(m+1))$ and mean square $v=(m-1)/12>0$. For a monic real-rooted $q$ of degree $m$ let $G_q(x)=q'(x)/(m q(x))$ to the right of its greatest root, and let $K_q(w)$ be its inverse there for $w>0$. For $x>R$, set $w=G_p(x)$. By symmetry,
$$
0\le w-\frac1x
 =\frac1m\sum_j\frac{r_j^2}{x(x^2-r_j^2)}
 \le \frac{v}{x(x^2-R^2)} .
$$
Thus $x-1/w\le x^2(w-1/x)\le v/(x-R)$. The finite free transform inequality bounds $K_{Q_{m,n}}(w)-1/w$ by $n(K_p(w)-1/w)$, by iteration at the same $w$. Since $K_p(w)=x$,
$$
\max\operatorname{root}(Q_{m,n})<K_{Q_{m,n}}(w)
\le x+(n-1)(x-1/w)\le x+\frac{nv}{x-R}.
$$
Taking $x=R+\sqrt{nv}$ and using symmetry yields
$$
\max_{B_{m,n}(z)=0}|\operatorname{Im}z|
\le \frac12\cot\!\left(\frac{\pi}{m+1}\right)
      +2\sqrt{\frac{n(m-1)}{12}} .
$$
The elementary boundary values apply for $m<2$ or $n=0$. For positive indices, $m+\sqrt{mn}\le 2m\sqrt n$, so the earlier theorem covers the full uniform order in Conjecture 9.7.

## Triage

The conjecture and the exact square sum hold unconditionally for the source polynomial. The growth endpoint is covered by the 2015 general theorem through the specialization above. The elementary coefficient proof gives the explicit constant and exhibits equality in the squared bound at degrees two and three. [Conjecture 9.7](https://arxiv.org/pdf/1708.09804v1#page=22) · [2015 finite free convolution theorem](https://arxiv.org/abs/1504.00350v1)

## ASSUMED-UNVERIFIED

Priority for a published box-polynomial specialization, the exact square sum, or this elementary proof remains undetermined. The cited general theorem already implies the conjectured order, and the cited root-line and coefficient results already supply the inputs to the exact formulas.
