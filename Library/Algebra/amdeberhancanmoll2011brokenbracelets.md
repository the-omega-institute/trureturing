---
bibkey: amdeberhancanmoll2011brokenbracelets
authors: Tewodros Amdeberhan, Mahir Bilen Can, Victor H. Moll
year: 2011
title: "Broken Bracelets, Molien Series, Paraffin Wax, and an Elliptic Curve of Conductor 48"
doi: 10.1137/110819925
url: https://arxiv.org/abs/1106.4693v1
claim: "In arXiv v1, Problem 3.3 asks for the irreducibility of the power-of-two necklace polynomials defined in equation (3.2)."
strata_touched: []
license: citation-only
triage: anchor
---

# Broken Bracelets, Molien Series, Paraffin Wax, and an Elliptic Curve of Conductor 48

## Verified locator

The author-hosted manuscript dated 10 October 2010 gives the same question as Problem 3.4 on printed p. 10. ArXiv v1 was submitted on 23 June 2011. The journal citation is *SIAM Journal on Discrete Mathematics* **25**(4) (2011), 1843–1859, published online on 20 December 2011. The numbered problem is cited to the inspected preprints. Access to the SIAM full text returned HTTP 403, leaving retention, numbering and wording in the journal version unverified. [2010 manuscript, p. 10](https://www.math.tulane.edu/~vhm/papers_html/par.pdf#page=10) · [arXiv version history](https://arxiv.org/abs/1106.4693v1) · [Journal record](https://doi.org/10.1137/110819925) · [Crossref](https://api.crossref.org/works/10.1137/110819925)

The pinned arXiv v1 PDF has SHA-256 `5d9b2c28aaa97ae22a57e7821ab345da9a4eba385c78c1a258d6859c638986d5`. Equation (3.2) on p. 10 gives $2N_t(Y)=(1+Y)^t+(1+Y^2)^{\lfloor t/2\rfloor}(1+Y)^{t\bmod 2}$. Example 3.1 gives $N_1=1+Y$ and $N_2=1+Y+Y^2$. Corollary 3.2 gives odd-multiple divisibility. Problem 3.3 asks, “Prove that $N_{2^j}(y)$ is irreducible.” The statement leaves the base ring and lower endpoint implicit. The dossier takes $\mathbb Q[Y]$ and all integers $j\ge0$. The two numerator terms are monic of degree $t$ and equal modulo $2$, so Gauss’s lemma gives the corresponding result in $\mathbb Z[Y]$. [Equation (3.2)](https://arxiv.org/pdf/1106.4693v1#page=10) · [Example, corollary and question](https://arxiv.org/pdf/1106.4693v1#page=11)

These are the row polynomials of Losanitsch’s triangle. Binary words of length $t$ counted by weight contribute $(1+Y)^t$. Under reversal the fixed words contribute $(1+Y^2)^{\lfloor t/2\rfloor}(1+Y)^{t\bmod 2}$ because each reflected pair has weight zero or two and the middle position, if present, has weight zero or one. Averaging counts each reversal orbit once. Cigler records the even and odd rows in §3.2, equation (3.6). [Cigler, p. 9](https://arxiv.org/pdf/1711.03340#page=9) · [OEIS A034851](https://oeis.org/A034851) · [Losanitsch (1897)](https://doi.org/10.1002/cber.189703002144)

Problem 3.6 on printed pp. 11–12 of arXiv v1 asks whether the coefficient rows of Equation (3.2) are infinitely log-concave under $L(a)_i=a_i^2-a_{i-1}a_{i+1}$. It requires nonnegative coefficients at every iteration, including iteration zero. Example 3.1 gives the row $(1,1,1)$ at $t=2$, which has a negative middle entry on the second iteration. The positive-index classification has fixed rows at $t=1,3$ and a second-iteration obstruction at index 1 for every other row. [Problem 3.6](https://arxiv.org/pdf/1106.4693v1#page=11) · [Preregistration #38018](https://github.com/the-omega-institute/trureturing/issues/38018) · [Proof dossier](../../Problems/amdeberhan-can-moll-2011-problem-3-6.md)

## Proof and attribution

The linear $N_1$ and the quadratic $N_2$ with discriminant $-3$ settle $j=0,1$. For $j\ge2$, set $m=2^{j-1}$ and $P(T)=T^m+1$. In characteristic two repeated squaring gives $P(T+1)\equiv T^m\pmod 2$. The constant term is $2$, so Eisenstein at $2$ proves that $P(T+1)$, hence $P$, is irreducible. With $a=2^{m/2}$, the norm value $2^m+1$ lies strictly between $a^2$ and $(a+1)^2$. A rational square that is integral has an integral square root, by reducing the square root to lowest terms.

The all-index assertion is a consequence of earlier irreducibility theory. For $j\ge2$, the substitution $Y=(1+X)/(1-X)$ gives
$$
(1-X)^{2m}N_{2m}\left(\frac{1+X}{1-X}\right)
 = 2^{m-1}G_m(X^2),
\qquad G_m(T)=(T+1)^m+2^m.
$$
Indeed $1+Y=2/(1-X)$ and $1+Y^2=2(1+X^2)/(1-X)^2$. The substitution is an invertible linear change $(U,V)\mapsto(V+U,V-U)$ on degree-$2m$ homogenizations. The dehomogenized polynomials both have degree $2m$, so neither homogenization has a factor $V$. A homogeneous factor of positive degree can dehomogenize to a constant only if it is a scalar multiple of a power of $V$. It follows that the change preserves irreducibility over $\mathbb Q$.

We have $G_m(T)=2^mP((T+1)/2)$, so $G_m$ is monic and irreducible over $\mathbb Q$. For any root $b$ of $G_m$, the product of its conjugates gives $\operatorname{N}_{\mathbb Q(b)/\mathbb Q}(b)=(-1)^mG_m(0)=2^m+1$. The nonsquare norm makes $X^2-b$ irreducible over $\mathbb Q(b)$. Capelli’s criterion then gives irreducibility of $G_m(X^2)$ over $\mathbb Q$. Butler’s 1957 paper documents the classical composition route, and Guersenzvaig states Capelli’s theorem explicitly in §3. [Butler (1957)](https://doi.org/10.1112/plms/s3-7.1.63) · [Capelli’s theorem in Guersenzvaig, §3](https://arxiv.org/pdf/1303.5333v2#page=3)

Guersenzvaig’s leading- and constant-coefficient criterion also applies directly. In Theorem 1.1 of arXiv:1303.5333v2 take the UFD $\mathbb Z$, composition exponent $2$, degree $m$ even, leading coefficient $1$, and constant coefficient $2^m+1$. The polynomial $G_m$ is primitive and irreducible in $\mathbb Z[T]$ by Gauss’s lemma. The only prime divisor of the composition exponent is $2$. For the unit $-1$, condition (A) holds since $-1$ is nonsquare. For the unit $1$, condition (B)(i) holds since $(-1)^mG_m(0)=2^m+1$ is nonsquare. Condition (B)(ii) imposes no requirement because $4\nmid 2$. The associated journal article appeared online on 22 November 2008 and in *Israel Journal of Mathematics* **169** (2009), 109–123. The exact hypothesis mapping uses the accessible 2013 arXiv version. Publisher metadata and the indexed review establish the earlier article and the scope of its criterion. [Theorem 1.1](https://arxiv.org/pdf/1303.5333v2#page=1) · [Publisher](https://doi.org/10.1007/s11856-009-0006-0) · [Crossref](https://api.crossref.org/works/10.1007/s11856-009-0006-0) · [zbMATH](https://zbmath.org/5508736)

For odd $t>1$, (3.2) factors as $N_t=(1+Y)N_{t-1}$. For even $t=2^j q$ with odd $q>1$, (3.2) is half the sum of the $q$th powers of $(1+Y)^{2^j}$ and $(1+Y^2)^{2^{j-1}}$, so $N_{2^j}$ is a proper factor. This gives the positive-index classification together with the power-of-two result. The dossier gives the direct field-norm proof in the original variables and records the scope of two local Lean checks. [Corollary 3.2](https://arxiv.org/pdf/1106.4693v1#page=11) · [Proof dossier](../../Problems/amdeberhan-can-moll-2011-necklace-polynomial-irreducibility.md) · [Original issue](https://github.com/the-omega-institute/trureturing/issues/37263)

## Literature scope

The inspected literature supplied a covering general criterion and no separately stated earlier resolution of this exact family. The problem and odd-multiple divisibility are credited to Amdeberhan, Can and Moll. The composition argument is credited to Capelli and the explicit coefficient criterion to Guersenzvaig. The norm proof is an exposition of this application. Publication priority beyond the inspected material remains unverified.

The independent review checked Cigler’s identical Losanitsch rows and Curiel, Gross and Harris’s work on broken bracelets and Kostant partition counts. The inspected texts supply the row formulas and enumeration context. Bassa and Menares study related substitutions over finite fields. Hyde studies the Möbius necklace polynomials $\frac1n\sum_{d\mid n}\mu(d)Y^{n/d}$, a different family. Exact-title, identifier and citation-index screening had partial coverage. The review could not verify the final SIAM text, the full Guersenzvaig journal text, or the restricted MathDB lookup. [Cigler](https://arxiv.org/abs/1711.03340) · [Curiel–Gross–Harris](https://arxiv.org/abs/2202.01416v1) · [Bassa–Menares](https://arxiv.org/abs/1909.02608v2) · [Hyde](https://arxiv.org/abs/1811.08601)
