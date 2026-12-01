---
slug: ehrenborg-happ-hedmark-hettle-2017-excedance-matrix-differences
bibkey: ehrenborghapphedmarkhettle2017boxpolynomials
doi: 10.48550/arXiv.1708.09804
url: https://arxiv.org/abs/1708.09804v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/AdjacentExcedanceSet
---

# Bivariate differences for the excedance matrix

## Problem

Ehrenborg, Happ, Hedmark and Hettle ask in Question 9.10 whether both forward differences can characterize the entire excedance matrix, extending the description of the rightmost column by a single difference. [Question 9.10, p. 22](https://arxiv.org/pdf/1708.09804v1#page=22) · [Definition 8.1, p. 19](https://arxiv.org/pdf/1708.09804v1#page=19) · [Source note](../Library/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials.md)

For every $m,n\ge0$, the two-forward-difference operator and finite entry formula give all $(m+1)(n+1)$ entries of the excedance matrix in Definition 8.1.

## Motivation

The relation behind adjacent excedance-set deletion can be represented on commutative symbols of the ordered words. In that representation, the failure of multiplication to be commutative is expressed by unit forward differences. The frozen motivation module concerns the swap and deletion decomposition for exact excedance positions. [Adjacent excedance-set decomposition](../D5/S3/Combinatorics/Permutation/AdjacentExcedanceSet.lean) · [Issue #37385](https://github.com/the-omega-institute/trureturing/issues/37385)

## Gap

<ul>
<li>

**The exact coefficient generating function predates Q9.10.** Carlitz and Scoville’s *Eulerian Numbers and Operators*, *Fibonacci Quarterly* 13 (1975), 71–83, equations (1.7)–(1.9), give $A(m,n;X,Y)$ with denominator $(m+n)!$ and generating function $(1+uF)^X(1+vF)^Y$, where $F=(e^u-e^v)/(u e^v-v e^u)$. Cancelling the common factor $u-v$ makes $F$ a formal series. Direct algebra gives

```math
     1+uF=\frac{e^u}{1-H},\qquad
     1+vF=\frac{e^v}{1-H}.
```

Thus $P_{m,n}=A(m,n;X,Y)$ coefficient for coefficient. Their (1.12) and §7 identify $c^{m,n}_{i,j}$ as the number of permutations of $m+n+1$ elements with $m$ ascents, $n$ descents, $i+1$ left-to-right maxima, and $j+1$ right-to-left maxima. Their rise/fall convention adds a rise at the left and a fall at the right. Equation (1.13) iterates the differential operator $Xu+Yv+uv(\partial_u+\partial_v)$ in the counting variables. The forward differences in this resolution act on $X,Y$, the record-count variables in this identification. The 1975 paper refers to their 1974 *Generalized Eulerian Numbers: Combinatorial Applications*. Dong, Lin and Pan, *The Ramanujan Journal*, equations (1.3)–(1.4), reproduce the same formula with a time variable and explicitly attribute it to the 1974 Theorem 9. [1975 full text](https://www.fq.math.ca/Scanned/13-1/carlitz.pdf#page=2) · [1975 DOI](https://doi.org/10.1080/00150517.1975.12430692) · [1974 DOI](https://doi.org/10.1515/crll.1974.265.110) · [Dong, Lin and Pan, journal article](https://doi.org/10.1007/s11139-024-00939-x) · [Equations (1.3)–(1.4)](https://arxiv.org/pdf/2404.09777#page=2)

</li>
<li>

**The closed Lie-algebra calculation was already available.** Van-Brunt and Visser, *J. Phys. A* 48 (2015), 225207, §III, give $\log(e^Pe^Q)=P+Q+f(\mu,\nu)[P,Q]$ for $[P,Q]=\mu P+\nu Q+\gamma I$, with explicit $f$. Use $P=r a,Q=s b$, so $[P,Q]=-rs(a+b)=-sP-rQ$ and $(\mu,\nu,\gamma)=(-s,-r,0)$. Their formula takes $(r,s)$ to $(r-rs f(-s,-r),s-rs f(-s,-r))$, a formal map with identity linear part. Its inverse is precisely $(u+L,v+L)$. To see the inverse directly in the triangular matrix method of their §VI, take $a=\left(\begin{smallmatrix}-1&0\\0&0\end{smallmatrix}\right)$, $b=\left(\begin{smallmatrix}1&1\\0&0\end{smallmatrix}\right)$. Writing $d=v-u$ and $\phi(d)=\sum_{k\ge1}d^{k-1}/k!$, equality of the upper-left entries of $e^{ra}e^{sb}$ and $e^{ua+vb}$ gives $s-r=d$. Equality of upper-right entries gives $e^d-e^{-r}=v\phi(d)$, hence $e^{-r}=1-u\phi(d)$. This recovers $r=U(1)$, $s=V(1)$. The representation is injective on the span of $a,b$, which suffices when comparing their BCH logarithms. The formal differential equation proves the identity directly in the enveloping algebra. Matone’s 2015 extension treats products of three exponentials and cites the same two-exponential formula. [Van-Brunt and Visser, §§III, VI, VII](https://arxiv.org/pdf/1501.02506v2) · [Journal DOI](https://doi.org/10.1088/1751-8113/48/22/225207) · [Matone, journal article](https://doi.org/10.1007/JHEP05(2015)113)

</li>
<li>

**The excedance algebra and matrix.** Ehrenborg and Steingrímsson (2000), Proposition 2.1, give the bracket recurrence. Clark and Ehrenborg (2013) introduce the algebra, as credited by arXiv v1 §8. The 2017 arXiv publication gives the two boundary lines, recurrence, example and Q9.10. Hedmark’s 2017 dissertation §3.4 contains the matrix and recurrence, and §3.5 contains the unimodality question. [Ehrenborg and Steingrímsson](https://www.ms.uky.edu/~jrge/Papers/Excedance.pdf) · [Clark and Ehrenborg](https://doi.org/10.1016/j.disc.2013.03.014) · [arXiv record](https://arxiv.org/abs/1708.09804) · [DataCite](https://api.datacite.org/dois/10.48550/arXiv.1708.09804) · [Ehrenborg’s bibliography](https://www.ms.uky.edu/~jrge/) · [Hedmark dissertation, archived full text](https://web.archive.org/web/20171011185520id_/http://uknowledge.uky.edu:80/cgi/viewcontent.cgi?article=1047&context=math_etds)

</li>
</ul>

[Carlitz–Scoville normalization and parameter correspondence](../Library/PermutationPatterns/carlitzscoville1975eulerianoperators.md)

## Route

### Normal forms and the finite-difference operator

Let $A_{\mathbb Z}=\mathbb Z\langle a,b\rangle/(ba-ab-a-b)$. For a word, order the pair consisting of its length and its number of $b$-before-$a$ inversions lexicographically. Replacing an occurrence of $ba$ by $ab+a+b$ strictly decreases this pair in each summand. Two distinct occurrences of $ba$ are disjoint, and performing both replacements in either order gives the same linear combination. Induction on the pair now gives the same reduction to ordered words for every choice of initial occurrence. The resulting linear map on the free algebra sends each $w(ba-ab-a-b)v$ to zero and fixes each $a^ib^j$. Since these products with words $w,v$ span the relation ideal, $a^ib^j$ form a basis over $\mathbb Z$. Each replacement weakly decreases both letter counts.

Write $E(m,n)$ for the sum of all words with exactly $m$ letters $a$ and $n$ letters $b$, including $E(0,0)=1$. Let $\mathcal N$ be the linear map $a^ib^j\mapsto X^iY^j$ on the quotient. It is a module isomorphism, and products in the quotient will be transported by explicit multiplication operators. Put

```math
 P_{m,n}=\mathcal N(E(m,n))=\sum_{i=0}^m\sum_{j=0}^n c^{m,n}_{i,j}X^iY^j .
```

Rows $i$ and columns $j$ increase from zero throughout. The forward differences are unit shifts less the identity, $\Delta_X f=f(X+1,Y)-f(X,Y)$ and $\Delta_Y f=f(X,Y+1)-f(X,Y)$. An expression such as $(X+Y)\Delta_X f$ applies the difference first. We extend the coefficients to $\mathbb Q$ for averaging. [Definition 8.1 and Example 8.2, arXiv v1, p. 19](https://arxiv.org/pdf/1708.09804v1#page=19)

Set $C=a+b$, so that $bC=C(b+1)$ and $Ca=(a+1)C$ by expansion of the relation. Induction gives $b^jC=C(b+1)^j$ and $Ca^i=(a+1)^i C$ for all $i,j\ge0$. Consequently

```math
\begin{aligned}
 b^j a &= a b^j+C\bigl((b+1)^j-b^j\bigr),\\
 b a^i &= a^i b+\bigl((a+1)^i-a^i\bigr)C .
\end{aligned}
```

In the first identity multiply by $a^i$ on the left and expand $C=a+b$ before the polynomial in $b$. In the second multiply by $b^j$ on the right and expand $C$ after the polynomial in $a$. All resulting terms are already ordered. On $f=X^iY^j$ this gives all four actions

```math
\begin{array}{ll}
 \mathcal N(a\,a^ib^j)=X f,&
 \mathcal N(a^ib^j a)=X f+(X+Y)\Delta_Y f,\\
 \mathcal N(b\,a^ib^j)=Y f+(X+Y)\Delta_X f,&
 \mathcal N(a^ib^j b)=Y f .
\end{array}
```

The calculation includes $i=0$ or $j=0$ because the difference of the corresponding constant is zero.

Take central variables $s,t$ and $W=sa+tb$. Write

```math
 \begin{aligned}
 \mathcal L f&=(sX+tY)f+t(X+Y)\Delta_X f,\\
 \mathcal R f&=(sX+tY)f+s(X+Y)\Delta_Y f,\\
 D_{s,t}f&=\tfrac12(\mathcal L+\mathcal R)f
 =(sX+tY)f+\tfrac12(X+Y)(s\Delta_Y f+t\Delta_X f).
 \end{aligned}
```

Linearity gives $\mathcal L\mathcal N(F)=\mathcal N(WF)$ and $\mathcal R\mathcal N(F)=\mathcal N(FW)$. For $F=W^k$ the two products are $W^{k+1}$, so induction from $k=0$ gives $\mathcal N(W^k)=D_{s,t}^k(1)$. The coefficient of $s^mt^n$ in $W^{m+n}$ is $E(m,n)$ with each word occurring once. Hence

```math
 \boxed{P_{m,n}(X,Y)=[s^m t^n]D_{s,t}^{\,m+n}(1).}
```

The same formula holds with $\mathcal L$ alone or $\mathcal R$ alone. The averaged operator has a factor $1/2$ at each iteration and the coefficient extraction has no factorial. In particular $P_{m,0}=X^m$ and $P_{0,n}=Y^n$.

Expanding the right action gives the source’s recursion, with $P$ zero when a subscript is negative,

```math
 P_{m,n}=\bigl(X+(X+Y)\Delta_Y\bigr)P_{m-1,n}+Y P_{m,n-1}.
```

For a term with old $Y$-degree $k$, $(Y+1)^k-Y^k=\sum_{h=0}^{k-1}\binom{k}{h}Y^h$. The coefficient moving $X^{i-1}Y^k$ to $X^iY^j$ is $\binom{k}{j}$ when $k\ge j$, including the unchanged $Y^k$ term from $X f$. The coefficient moving $X^iY^k$ to $X^iY^j$ is $\binom{k}{j-1}$ when $k\ge j$, and zero otherwise. In particular $k=j-1$ contributes zero to the latter sum. [Proposition 8.7, arXiv v1, p. 20](https://arxiv.org/pdf/1708.09804v1#page=20)

### Ordered exponential

Use central variables $u,v$, a separate formal time $z$, and $A_{\mathbb Q}=\mathbb Q\otimes_{\mathbb Z}A_{\mathbb Z}$. Set $d=v-u$ and define scalar series

```math
 Q(z)=1-u\sum_{k\ge1}\frac{d^{k-1}z^k}{k!},\qquad
 U(z)=-\log Q(z),\qquad V(z)=U(z)+dz.
```

Everything here is formal over $\mathbb Q[u,v][[z]]$. In particular $Q(0)=1$ and the definition uses only division by nonzero integers. Coefficient differentiation yields $Q'=dQ-v$, so $U'=-d+ve^U$ and $V'=ve^U$, where $U=U(z)$, $V=V(z)$.

With $[r,s]=rs-sr$, the relation gives $[a,b]=-C$ and $[a,C]=-C$. In a separate scalar variable $w$, $G(w)=e^{wa}b e^{-wa}$ satisfies $G'=[a,G]$, $G(0)=b$. The coefficients are determined recursively and give $G(w)=b+(e^{-w}-1)C$. Substitute $w=U(z)$. For $F(z)=e^{Ua}e^{Vb}$, formal differentiation and multiplication on the right by $F^{-1}$ give

```math
 F'F^{-1}=U'a+V'\bigl(b+(e^{-U}-1)C\bigr)
          =(U'+V'(e^{-U}-1))a+V'e^{-U}b
          =ua+vb.
```

Thus $F'=(ua+vb)F$ and $F(0)=1$. The recurrence $(k+1)[z^{k+1}]F=(ua+vb)[z^k]F$ uniquely gives $F=e^{z(ua+vb)}$. Each $z^k$ coefficient above is homogeneous of degree $k$ in $u,v$, so substituting $z=1$ is well defined degree by degree in $A_{\mathbb Q}[[u,v]]$.

Let

```math
 H=\sum_{p,q\ge1}\frac{u^pv^q}{(p+q)!},\qquad L=-\log(1-H).
```

The identity $d e^u Q(1)=v e^u-u e^v$ follows from the defining sum for $Q$. The terms of exponential order zero give $d$, and order one cancels. For every $r\ge2$,

```math
 vu^r-uv^r=-(v-u)uv\sum_{h=0}^{r-2}u^{r-2-h}v^h .
```

After the factors $1/r!$ are included, this yields $v e^u-u e^v=d(1-H)$. Cancellation of the common factor $d$ is an equality of formal series in the integral domain $\mathbb Q[[u,v]]$. Hence $U(1)=u+L$ and $V(1)=v+L$, using the scalar formal logarithm. On either axis $L=0$. On $u=v=w$, $1-H=(1-w)e^w$, so $U(1)=V(1)=-\log(1-w)$. This also follows from $Q(z)=1-wz$ when $d=0$.

We obtain the ordered identity and its matrix coefficients

```math
 \boxed{e^{ua+vb}=e^{(u+L)a}e^{(v+L)b},\qquad
 c^{m,n}_{i,j}=\frac{(m+n)!}{i!\,j!}[u^m v^n](u+L)^i(v+L)^j.}
```

The coefficient on the left in the exponential is $E(m,n)/(m+n)!$. On the right the ordered coefficient of $a^ib^j$ is $(u+L)^i(v+L)^j/(i!j!)$. The integral basis and the injective extension to $\mathbb Q$ identify these with the original integer entries. Applying $\mathcal N$ coefficientwise gives the generating function

```math
 \sum_{m,n\ge0}\frac{u^m v^n}{(m+n)!}P_{m,n}(X,Y)
  =e^{Xu+Yv}(1-H)^{-(X+Y)} .
```

Here the scalar formal power means $\exp(-(X+Y)\log(1-H))$.

### A finite entry formula and the source example

Put $N=m+n$, $S=X+Y$, and $(S)^{\overline k}=\prod_{h=0}^{k-1}(S+h)$, with empty product $1$. The binomial expansion $(1-H)^{-S}=\sum_{k\ge0}(S)^{\overline k}H^k/k!$ follows by coefficient comparison in the formal equation $(1-z)f'(z)=Sf(z)$, $f(0)=1$, before substituting $z=H$. Define

```math
 A_k(p,q)=
 \sum_{\substack{p_1+\cdots+p_k=p,\ q_1+\cdots+q_k=q\\
                  p_\ell,q_\ell\ge1}}
          \prod_{\ell=1}^k \frac{1}{(p_\ell+q_\ell)!},\qquad
 A_0(p,q)=\mathbf1_{p=q=0}.
```

The tuples are ordered. An empty summation is zero. For $0\le i\le m,0\le j\le n$, write $\left[{k\atop r}\right]$ for the unsigned Stirling number of the first kind, defined by $[S^r](S)^{\overline k}$ and zero outside $0\le r\le k$. In each summand set $r=i+j-\alpha-\beta$. Then

```math
 \boxed{c^{m,n}_{i,j}
 =N!\sum_{\alpha=0}^i\sum_{\beta=0}^j
       \sum_{k=0}^{\min(m-\alpha,n-\beta)}
       \frac{A_k(m-\alpha,n-\beta)}{\alpha!\,\beta!\,k!}
       \left[{k\atop r}\right]\binom{r}{i-\alpha}.}
```

Indeed $H^k$ has coefficient $A_k$, and $[X^{i-\alpha}Y^{j-\beta}](X+Y)^r=\binom{r}{i-\alpha}$. The two exponential factors supply $X^\alpha Y^\beta/(\alpha!\beta!)$. Each $H$ uses at least one of each variable, giving the displayed bound on $k$. This is a finite sum of rational numbers with an integral result, including $N=0$, and needs no other matrix entries as inputs.

For $m=n=2$, work modulo $u^3,v^3$. Here $H=uv/2+(u^2v+uv^2)/6+u^2v^2/24$ and $H^2=u^2v^2/4$. The three contributions to $[u^2v^2]$ from powers $H^0,H^1,H^2$ are

```math
 \frac{X^2Y^2}{4},\qquad S\left(\frac{XY}{2}+\frac{S}{6}+\frac1{24}\right),
 \qquad \frac{S(S+1)}8 .
```

Multiplying by $4!$ gives $6X^2Y^2+12XY S+7S^2+4S$. The right finite-difference recursion also gives $P_{1,2}=3XY^2+S(3Y+1)$, $P_{2,1}=3X^2Y+S(3X+1)$, and $\Delta_Y P_{1,2}=6XY+6S+4$. Thus $Y P_{2,1}+X P_{1,2}+S\Delta_Y P_{1,2}$ gives the same polynomial. With increasing $i,j$ the result is

```math
 M(2,2)=\begin{pmatrix}0&4&7\\4&14&12\\7&12&6\end{pmatrix}.
```

The displayed simplification after Corollary 8.9 in arXiv v1 omits a term. For $m,n\ge1$, in the ordered-series formula for $i=m-1,j=n-1$, one replacement by $L$ contributes $((m-1)+(n-1))/6$ inside the factorial prefactor. This uses the $u^2v$ or $uv^2$ term of $L$, respectively. Two replacements must take one from each factor and contribute $(m-1)(n-1)/4$ using $uv/2$ in each $L$. Larger numbers of replacements have total degree too high. Thus the entry is $\binom{N}{m}mn(3mn-m-n-1)/12$, giving $14$ in Example 8.2. [Example 8.2](https://arxiv.org/pdf/1708.09804v1#page=19) · [Displayed formula after Corollary 8.9](https://arxiv.org/pdf/1708.09804v1#page=21)

### Recovery of the rightmost column

Write $T_{m,n}(X)=[Y^n]P_{m,n}$, and let $E_Xg(X)=g(X+1)$. Right multiplication by $a$ adds $X$ at the top degree and adds $n$ from $Y\Delta_Y$ there. The term $X\Delta_Y$ lowers the $Y$-degree. From the right recurrence one has

```math
 T_{m,n}=(X+n)T_{m-1,n}+T_{m,n-1}.
```

The left action also gives $P_{m,n}=X P_{m-1,n}+(Y+(X+Y)\Delta_X)P_{m,n-1}$. Its top column satisfies

```math
 T_{m,n}=X T_{m-1,n}+E_X T_{m,n-1}
 \quad(m,n\ge1),\qquad T_{m,0}=X^m,\quad T_{0,n}=1 .
```

These are the recursion and axes of the box polynomial. To derive the source’s difference formula, write $M_X$ for multiplication by $X$. The identity $\Delta_X M_X=M_X\Delta_X+E_X$, together with $E_X\Delta_X=\Delta_XE_X$, gives $\Delta_X^n M_X=M_X\Delta_X^n+nE_X\Delta_X^{n-1}$ for $n\ge1$ by induction. It shows that $\Delta_X^n X^{m+n}/n!$ satisfies the left recursion. The axis $m=0$ follows because the $n$ differences successively lower the degree of $X^n$ and multiply its leading coefficient by $n,n-1,\ldots,1$. This gives

```math
 \boxed{T_{m,n}(X)=B_{m,n}(X)=\frac{1}{n!}\Delta_X^n X^{m+n}
       =\frac1{n!}\sum_{\ell=0}^n(-1)^{n-\ell}\binom{n}{\ell}(X+\ell)^{m+n}.}
```

The box-polynomial identification uses the recursion and axes, which determine the family. [Proposition 2.4](https://arxiv.org/pdf/1708.09804v1#page=3) · [Theorem 2.6](https://arxiv.org/pdf/1708.09804v1#page=4) · [Proposition 8.4](https://arxiv.org/pdf/1708.09804v1#page=19)

The ordered-series formula also gives the same factor $1/n!$ directly. The series $v+L$ is divisible by $v$, and its linear coefficient in $v$ is $1+[v]H=(e^u-1)/u$, interpreted as a formal series. Taking $[Y^n v^n]$ of the generating function therefore gives $e^{Xu}((e^u-1)/u)^n/n!$. Multiplying $[u^m]$ of this by $N!$ is equivalent to taking $N![u^N]e^{Xu}(e^u-1)^n/n!$. This is precisely the displayed difference by the binomial theorem. Expanding $(e^u-1)^n/n!=\sum_{r\ge0}{r\brace n}u^r/r!$, by counting surjections onto $n$ labelled boxes and dividing by $n!$, gives $c^{m,n}_{i,n}=\binom{m+n}{i}{m+n-i\brace n}$. This includes ${0\brace 0}=1$, with ${r\brace 0}=0$ for $r>0$. [Corollary 8.9](https://arxiv.org/pdf/1708.09804v1#page=21)

## Falsifier

An admissible entry differing from the coefficient of the integral word sum would refute the claimed bridge. The axes, the $(2,2)$ example and the box-polynomial boundary test the normalization and which variables the differences act on.

## Evidence

A scoped Lean 4.35.0 scratch check compiled the quotient's linear normal-form equivalence, its left and right multiplication formulas, and the equality of the integral word-sum entries with the coefficient of the averaged difference polynomial for all natural indices. The entry theorem's axioms are `propext`, `Classical.choice` and `Quot.sound`. The ordered exponential, finite coefficient sum and rightmost-column recovery have the written proofs here.

Exact rational arithmetic agrees across direct word rewriting, the averaged difference operator, the finite entry sum and the Stirling formula for the rightmost column on 1,001 entries in the 66 matrices with $m+n\le10$. Direct permutation enumeration agrees for $m+n\le6$. The written proof above covers all parameters. [Independent verification registration](https://github.com/the-omega-institute/trureturing/issues/37385#issuecomment-7306356174)

## Triage

Theorem. The written proof resolves Question 9.10 on the full index range.

## ASSUMED-UNVERIFIED

The 1975 journal text directly provides the matching series and coefficients. The 1974 formula is also attributed to Theorem 9 by Dong, Lin and Pan. Verification of the 1974 paper and Clark and Ehrenborg's 2013 paper used their bibliographic records and the cited secondary passages because the primary full texts were unavailable at the consulted endpoints. Priority for the specific forward-difference realization on the ordered excedance basis remains undetermined. [1974 journal record](https://doi.org/10.1515/crll.1974.265.110) · [1975 journal text](https://www.fq.math.ca/Scanned/13-1/carlitz.pdf#page=2) · [Dong, Lin and Pan](https://doi.org/10.1007/s11139-024-00939-x) · [Clark and Ehrenborg](https://doi.org/10.1016/j.disc.2013.03.014)

The result controls single entries. Conjecture 9.8 concerns every square minor of the matrix after reversing its rows. [Conjecture 9.8, p. 22](https://arxiv.org/pdf/1708.09804v1#page=22)
