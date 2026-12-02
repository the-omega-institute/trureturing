---
slug: amdeberhan-can-moll-2011-necklace-polynomial-irreducibility
bibkey: amdeberhancanmoll2011brokenbracelets
doi: 10.1137/110819925
url: https://arxiv.org/abs/1106.4693v1
triage: theorem
motivation_gids:
  - D5/S1/Dynamics/Symbolic/KhetanBinomialIrreducibility.X_pow_sub_C_irreducible_of_intDegree_coprime
---

# Irreducibility of the power-of-two necklace polynomials

## Problem

Tewodros Amdeberhan, Mahir Bilen Can and Victor H. Moll ask in arXiv:1106.4693v1, Problem 3.3, printed p. 11:

> Prove that $N_{2^j}(y)$ is irreducible.

Equation (3.2), printed p. 10, defines the polynomial for each positive integer $t$ by
$$
N_t(Y)=\frac{(1+Y)^t+(1+Y^2)^{\lfloor t/2\rfloor}(1+Y)^{t\bmod 2}}{2}.
$$
The problem line leaves the coefficient ring and the starting index implicit. Here the assertion is that $N_{2^j}$ is irreducible in $\mathbb Q[Y]$ for every integer $j\ge 0$. It follows over $\mathbb Z[Y]$ as well. [Equation (3.2)](https://arxiv.org/pdf/1106.4693v1#page=10) · [Problem 3.3](https://arxiv.org/pdf/1106.4693v1#page=11) · [Issue #37263](https://github.com/the-omega-institute/trureturing/issues/37263)

## Motivation

These are the row polynomials of Losanitsch’s triangle. Binary words of length $t$ counted by weight contribute $(1+Y)^t$. Under reversal the fixed words contribute $(1+Y^2)^{\lfloor t/2\rfloor}(1+Y)^{t\bmod 2}$ because each reflected pair has weight zero or two and the middle position, if present, has weight zero or one. Averaging counts each reversal orbit once. Cigler records the even and odd rows in §3.2, equation (3.6). [Cigler, p. 9](https://arxiv.org/pdf/1711.03340#page=9) · [OEIS A034851](https://oeis.org/A034851) · [Losanitsch (1897)](https://doi.org/10.1002/cber.189703002144)

The proof uses a field norm to obstruct a square and force irreducibility. The frozen motivation declaration uses field norms and integer degree to prove binomial irreducibility over a rational function field. The two applications have different base fields and the frozen declaration is a thematic link. [Frozen motivation source](../D5/S1/Dynamics/Symbolic/KhetanBinomialIrreducibility.lean)

## Gap

The author-hosted manuscript dated 10 October 2010 gives the same question as Problem 3.4 on printed p. 10. ArXiv v1 was submitted on 23 June 2011. The journal citation is *SIAM Journal on Discrete Mathematics* **25**(4) (2011), 1843–1859, published online on 20 December 2011. The numbered problem is cited to the inspected preprints. Access to the SIAM full text returned HTTP 403, leaving retention, numbering and wording in the journal version unverified. [2010 manuscript, p. 10](https://www.math.tulane.edu/~vhm/papers_html/par.pdf#page=10) · [arXiv version history](https://arxiv.org/abs/1106.4693v1) · [Journal record](https://doi.org/10.1137/110819925) · [Crossref](https://api.crossref.org/works/10.1137/110819925)

The named problem follows from the earlier composition theory via the change of variables below. The source note records the related literature and its scope. [Source note](../Library/Algebra/amdeberhancanmoll2011brokenbracelets.md)

## Route

### Field-norm proof

The two numerator summands of $N_t$ are monic of degree $t$. They agree modulo $2$ by $(1+Y)^2=1+Y^2$ in $\mathbb F_2[Y]$, so $N_t$ is monic of degree $t$ in $\mathbb Z[Y]$. Gauss’s lemma identifies irreducibility over $\mathbb Z$ and over $\mathbb Q$ for these polynomials.

For $j=0$, $N_1(Y)=1+Y$ is linear. For $j=1$, $N_2(Y)=Y^2+Y+1$ has discriminant $-3$ and is irreducible over $\mathbb Q$.

For $j\ge 2$, put $m=2^{j-1}$, an even power of two. Choose a root $\alpha$ of $N_{2m}$ in an algebraic closure of $\mathbb Q$. It satisfies $(1+\alpha)^{2m}=-(1+\alpha^2)^m$. If $1+\alpha^2=0$, this equality forces $\alpha=-1$, which gives $1+\alpha^2=2$. Hence
$$
\zeta=\frac{(1+\alpha)^2}{1+\alpha^2}\in\mathbb Q(\alpha),
\qquad
\zeta^m=-1.
$$
Let $P(T)=T^m+1$. Repeated squaring modulo $2$ gives $P(T+1)\equiv T^m\pmod 2$. The constant term of $P(T+1)$ is $2$, so Eisenstein’s criterion at $2$ makes $P(T+1)$ irreducible. Translation is invertible, which proves that $P$ is irreducible and is the minimal polynomial of $\zeta$. Thus $K=\mathbb Q(\zeta)$ is an intermediate field of degree $m$ over $\mathbb Q$.

Cross-multiplication gives
$$
(1-\zeta)\alpha^2+2\alpha+(1-\zeta)=0.
$$
Since $\zeta^m=-1$, its leading coefficient $1-\zeta$ is nonzero. This quadratic over $K$ has discriminant $4\delta$ with $\delta=\zeta(2-\zeta)$. The $m$ embeddings of $K$ into an algebraic closure of $\mathbb Q$ send $\zeta$ to the $m$ distinct roots of $P$. Taking products over the embeddings gives
$$
\operatorname{N}_{K/\mathbb Q}(\zeta)=(-1)^mP(0)=1,\qquad
\operatorname{N}_{K/\mathbb Q}(2-\zeta)=P(2)=2^m+1.
$$
The norm of $\delta$ is therefore $2^m+1$. With $a=2^{m/2}$, we have $a^2<2^m+1<(a+1)^2$. A rational square that is an integer is the square of an integer, since for a reduced fraction $u/v$ the integrality of $u^2/v^2$ forces $v=1$ when $v>0$. Thus $2^m+1$ is nonsquare in $\mathbb Q$. If $\delta$ were a square in $K$, its norm would be a square in $\mathbb Q$. This proves that $\delta$ and $4\delta$ are nonsquare in $K$.

The quadratic is irreducible over $K$, so $[K(\alpha):K]=2$. As $K\subseteq\mathbb Q(\alpha)$, we have $K(\alpha)=\mathbb Q(\alpha)$. The tower law gives $[\mathbb Q(\alpha):\mathbb Q]=2m$. The minimal polynomial of $\alpha$ divides $N_{2m}$. Both are monic of degree $2m$, so they coincide.

For the converse at positive indices, an odd $t>1$ satisfies $N_t=(1+Y)N_{t-1}$ by (3.2). For an even non-power of two $t=2^j q$ with $j\ge1$ and odd $q>1$, put $A=(1+Y)^{2^j}$ and $B=(1+Y^2)^{2^{j-1}}$. Then $2N_t=A^q+B^q$ and $2N_{2^j}=A+B$. Oddness of $q$ implies that $A+B$ divides $A^q+B^q$, and $0<2^j<t$ makes this a proper factor. Thus exactly the positive indices that are powers of two give irreducible polynomials. The odd-multiple divisibility is due to Amdeberhan, Can and Moll. [Corollary 3.2, p. 11](https://arxiv.org/pdf/1106.4693v1#page=11)

### Reduction to the earlier criteria

The all-index assertion is a consequence of earlier irreducibility theory. For $j\ge2$, the substitution $Y=(1+X)/(1-X)$ gives
$$
(1-X)^{2m}N_{2m}\left(\frac{1+X}{1-X}\right)
 = 2^{m-1}G_m(X^2),
\qquad G_m(T)=(T+1)^m+2^m.
$$
Indeed $1+Y=2/(1-X)$ and $1+Y^2=2(1+X^2)/(1-X)^2$. The substitution is an invertible linear change $(U,V)\mapsto(V+U,V-U)$ on degree-$2m$ homogenizations. The dehomogenized polynomials both have degree $2m$, so neither homogenization has a factor $V$. A homogeneous factor of positive degree can dehomogenize to a constant only if it is a scalar multiple of a power of $V$. It follows that the change preserves irreducibility over $\mathbb Q$.

We have $G_m(T)=2^mP((T+1)/2)$, so $G_m$ is monic and irreducible over $\mathbb Q$. For any root $b$ of $G_m$, the product of its conjugates gives $\operatorname{N}_{\mathbb Q(b)/\mathbb Q}(b)=(-1)^mG_m(0)=2^m+1$. The nonsquare norm makes $X^2-b$ irreducible over $\mathbb Q(b)$. Capelli’s criterion then gives irreducibility of $G_m(X^2)$ over $\mathbb Q$. Butler’s 1957 paper documents the classical composition route, and Guersenzvaig states Capelli’s theorem explicitly in §3. [Butler (1957)](https://doi.org/10.1112/plms/s3-7.1.63) · [Capelli’s theorem in Guersenzvaig, §3](https://arxiv.org/pdf/1303.5333v2#page=3)

Guersenzvaig’s leading- and constant-coefficient criterion also applies directly. In Theorem 1.1 of arXiv:1303.5333v2 take the UFD $\mathbb Z$, composition exponent $2$, degree $m$ even, leading coefficient $1$, and constant coefficient $2^m+1$. The polynomial $G_m$ is primitive and irreducible in $\mathbb Z[T]$ by Gauss’s lemma. The only prime divisor of the composition exponent is $2$. For the unit $-1$, condition (A) holds since $-1$ is nonsquare. For the unit $1$, condition (B)(i) holds since $(-1)^mG_m(0)=2^m+1$ is nonsquare. Condition (B)(ii) imposes no requirement because $4\nmid 2$. The associated journal article appeared online on 22 November 2008 and in *Israel Journal of Mathematics* **169** (2009), 109–123. The exact hypothesis mapping uses the accessible 2013 arXiv version. Publisher metadata and the indexed review establish the earlier article and the scope of its criterion. [Theorem 1.1](https://arxiv.org/pdf/1303.5333v2#page=1) · [Publisher](https://doi.org/10.1007/s11856-009-0006-0) · [Crossref](https://api.crossref.org/works/10.1007/s11856-009-0006-0) · [zbMATH](https://zbmath.org/5508736)

## Falsifier

A factorization of $N_{2^j}$ into two positive-degree polynomials in $\mathbb Q[Y]$ at any $j\ge0$ would refute the stated assertion. A square root of $\zeta(2-\zeta)$ in $\mathbb Q(\zeta)$ for a root of $T^m+1$ with $m=2^{j-1}$ and $j\ge2$ would invalidate the quadratic step. The norm computation rules out that square root uniformly.

## Evidence

The independent source and proof review kernel-checked eleven auxiliary statements covering the endpoints, root algebra, nonsquare argument and conditional degree reconstruction. Its formal checks take cyclotomic irreducibility and the two norm evaluations as inputs. A separate scratch implementation using pinned Mathlib proves the full rational endpoint `BraceletIrreducibility.necklace_pow_two_irreducible (j : ℕ) : Irreducible (necklace (2 ^ j))`, with `necklace` defined by (3.2). Both replays passed with Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and two threads. The reported axiom closure is `propext`, `Classical.choice` and `Quot.sound`. The classification at all positive indices and the transfer to $\mathbb Z[Y]$ are given in the written proof. The Lean evidence is local scratch work outside the canonical Lean library and freeze ledger.

The candidate proof preceded registration. The registered forecast concerned independent verification of the candidate for every natural $j$. [Registration](https://github.com/the-omega-institute/trureturing/issues/37263#issuecomment-7303129483)

## Triage

Theorem-level written proof for arXiv v1 Problem 3.3. The result is covered by earlier literature. The inspected literature supplied a covering general criterion and no separately stated earlier resolution of this exact family. The problem and odd-multiple divisibility are credited to Amdeberhan, Can and Moll. The composition argument is credited to Capelli and the explicit coefficient criterion to Guersenzvaig. The norm proof is an exposition of this application. Publication priority beyond the inspected material remains unverified.

## ASSUMED-UNVERIFIED

Literature completeness and first publication of an explicit solution in the source’s variables remain unverified. The final SIAM problem wording and numbering and the exact numbered statement in Guersenzvaig’s version of record were outside the accessible full text.
