---
slug: gawron-ulas-2024-composition-sign-conjecture-3-5
bibkey: gawronulas2024compositions
doi: 10.1007/s11139-024-01006-1
url: https://arxiv.org/abs/2401.17386v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Partitions/GawronUlasFactorialSignConjecture.result
---

# Gawron–Ulas sign periodicity for weighted ordered compositions

## Problem

Fix an even integer $m\ge 2$ and put $p=m+1$. Let $c_m(i,n)$ count ordered lists of $i$ parts in $\{1,\ldots,m\}$ whose sum is $n$. Include the empty list at $i=n=0$ and set $0^0=1$. For integers $n,k\ge 0$ define
$$
S_{m,k}(n)=\sum_{i=0}^{n}(-1)^i i^k c_m(i,n),\qquad
a_{m,k}(n)=(-1)^n S_{m,k}(n),\qquad
\varepsilon_{m,k}(n)=\operatorname{sgn}a_{m,k}(n),
$$
where $\operatorname{sgn}(0)=0$. The weight is the one in the introductions. Both abstracts display $(-1)^k$ in place of $(-1)^i$. [Preprint, p. 2](https://arxiv.org/pdf/2401.17386v1#page=2) · [Journal, p. 3](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=3)

Conjecture 3.5 in Filip Gawron and Maciej Ulas, *Signs behaviour of sums of weighted numbers of compositions*, is Conjecture 3.7 in the journal. Both print eventual periodicity of period length $2p$ for $a_{m,k}$ and give the word $(1_p,(-1)_p)$ for $k\ge 2p$, where each subscript indicates repetition. The preceding remarks discuss the signs. Does the sign sequence have eventual period length $2p$ for every $k\ge 0$, with that two-block word up to cyclic shift for $k\ge 2p$? [Preprint, p. 8, Remark 3.4 and Conjecture 3.5](https://arxiv.org/pdf/2401.17386v1#page=8) · [Journal, p. 10, Remark 3.6 and Conjecture 3.7](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=10)

## Motivation

Proposition 3.3(2) of the preprint and Proposition 3.4(2) of the journal already give the even-$m$ word at $k=0$. The motivating frozen partition result concerns unordered factorial parts. Order changes the count and the generating function here. [Preprint, p. 7](https://arxiv.org/pdf/2401.17386v1#page=7) · [Journal, p. 9](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=9) · [Factorial-partition dossier](gawron-ulas-2022-factorial-sign-conjecture-4-4.md)

## Gap

In a residue class where the degree-$k$ term cancels, the sign of that coefficient leaves the eventual sign undetermined. Periodicity on each residue also allows a smaller period until the cyclic word is shown to have no smaller positive shift symmetry.

## Route

### Refutation of the printed integer statement

For $m=2$ and $k=1$, every integer $q\ge 0$ satisfies
$$
a_{2,1}(6q)=2q.
$$
To see this, a part of size $b$ contributes $(-1)^{1+b}x^b$ after including both signs $(-1)^i$ and $(-1)^n$. Thus the contribution of one part of size $1$ or $2$ is $z=x-x^2$. The ordinary generating series for $a_{2,1}$ is $\sum_{i\ge 0}i z^i=z/(1-z)^2$. This identity follows by formally differentiating the geometric series and multiplying by $z$. Since $1-z=(1+x^3)/(1+x)$,
$$
\sum_{n\ge 0} a_{2,1}(n)x^n
=\frac{1}{(1-z)^2}-\frac{1}{1-z}
=\frac{(1+x)^2}{(1+x^3)^2}-\frac{1+x}{1+x^3}.
$$
At degree $6q$, only the constant term of each numerator contributes, since both denominators expand in powers of $x^3$ and the numerators have degree less than $3$. The coefficients of $y^{2q}$ in $(1+y)^{-1}$ and $(1+y)^{-2}$ are $1$ and $2q+1$, respectively. For the second identity, multiply two copies of $\sum_{\ell\ge 0}(-1)^\ell y^\ell$ and count the $2q+1$ pairs of nonnegative exponents summing to $2q$. The difference is $2q$. Every eventually periodic integer sequence is bounded because it repeats a finite list after a finite prefix, so this example defeats eventual periodicity with any period.

### Sign theorem

For every even $m\ge 2$ and every integer $k\ge 0$, the least eventual period of $\varepsilon_{m,k}$ is $2p$.

- If $0\le k\le m-2$, the eventual word starting at residue $0$ modulo $2p$ is
  $$
  (+1)^{k+2}\,0^{m-k-1}\,(-1)^{k+2}\,0^{m-k-1},
  $$
  with exponents denoting repetition. Each displayed zero residue is identically zero for all $n\ge 0$ in that residue. For $k=0$ the entire word holds from $n=0$.
- If $k\ge m-1$, set $\alpha=\lfloor k/2\rfloor-m/2+1$. For all sufficiently large $n$,
  $$
  \varepsilon_{m,k}(n)=
  \begin{cases}
  +1,&0\le (n-\alpha)\bmod 2p<p,\\
  -1,&p\le (n-\alpha)\bmod 2p<2p.
  \end{cases}
  $$
  Here the remainder is taken in $\{0,\ldots,2p-1\}$. The word starting at residue $\alpha$ has $p$ positive signs followed by $p$ negative signs. The zero classes in the first case make the threshold $m-1$ sharp.

### Generating series and polynomials on residue classes

The journal introduction credits the composition generating functions, including $C_A(t,x)=1/(1-t f_A(x))$ with $f_A(x)=\sum_{b\in A}x^b$, to Silvia Heubach and Toufik Mansour, *Compositions of n with parts in a set*, *Congr. Numer.* **168** (2004), 127–143. [Journal introduction, p. 3](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=3) · [Journal bibliography, p. 15](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=15)

Let
$$
D(x)=1+\sum_{b=1}^{m}(-x)^b=\frac{1+x^p}{1+x}.
$$
The last equality follows by multiplying by $1+x$ and using that $p$ is odd. Given the part weight $(-1)^{1+b}x^b$, the total contribution of lists of length $i$ before including $i^k$ is $(1-D(x))^i$. Therefore
$$
\sum_{n\ge 0}a_{m,k}(n)x^n
=\sum_{i\ge 0} i^k (1-D(x))^i.
$$
This substitution is valid for formal power series because $1-D(x)$ has constant term zero.

Gawron and Ulas use $t\,d/dt$ to weight each length-$i$ term by $i^k$ in §2, Lemma 2.1(4), then evaluate at $t=-1$ in the following equation. Here the substitution $z=t f_A(-x)$ incorporates the sign $(-1)^n$ and gives $z=1-D(x)$ at $t=-1$ for $A=\{1,\ldots,m\}$. [Journal §2, p. 4](https://link.springer.com/content/pdf/10.1007/s11139-024-01006-1.pdf#page=4) · [Preprint §2, p. 3](https://arxiv.org/pdf/2401.17386v1#page=3)

For a variable $z$, applying $z\,d/dz$ $k$ times to $(1-z)^{-1}$ gives $\sum_{i\ge 0}i^k z^i$ with the stated convention at $k=0$. With $y=(1-z)^{-1}$, the operator is $y(y-1)d/dy$, since $dy/dz=y^2$ and $zy^2=y(y-1)$. Define $R_0(y)=y$ and
$$
R_{k+1}(y)=y(y-1)R_k'(y),\qquad
R_k(y)=\sum_{j=1}^{k+1}\gamma_{k,j}y^j.
$$
Thus the series for $a_{m,k}$ is $R_k(D(x)^{-1})$. The recurrence gives degree $k+1$ and zero constant term. For $k\ge 1$ the two highest coefficients are
$$
\gamma_{k,k+1}=k!,\qquad \gamma_{k,k}=-\frac{(k+1)k!}{2}.
$$
Indeed, $R_1(y)=y^2-y$. If the top coefficients of $R_k$ are $A$ and $B$, those of $R_{k+1}$ are $(k+1)A$ and $kB-(k+1)A$. Substituting the claimed values gives $(k+1)!$ and $-(k+2)(k+1)!/2$.

For $j\ge 1$,
$$
D(x)^{-j}=(1+x)^j\sum_{q\ge 0}(-1)^q\binom{q+j-1}{j-1}x^{pq}.
$$
In the $j$ copies of $(1+x^p)^{-1}$, the coefficient at $x^{pq}$ is $(-1)^q$ times the number of $j$ nonnegative exponents summing to $q$. Inserting $j-1$ separators among $q$ marks counts these choices by $\binom{q+j-1}{j-1}$. A numerator term of degree $t$ contributes only if $0\le t\le j$, $t\equiv n\pmod p$, and $q=(n-t)/p\ge 0$. When $n\ge k+1$, the last inequality holds automatically. For such $n$ we obtain
$$
a_{m,k}(n)=
\sum_{j=1}^{k+1}\gamma_{k,j}
\sum_{\substack{0\le t\le j\\t\equiv n\bmod p}}
(-1)^{(n-t)/p}\binom jt
\binom{(n-t)/p+j-1}{j-1}.
\tag{1}
$$
Fix any representative $r$ of a residue modulo $2p$. For $n\equiv r\pmod{2p}$ the parity factor is $(-1)^{(t-r)/p}$. Replacing the final binomial factor in (1) by the polynomial
$$
\frac{1}{(j-1)!\,p^{j-1}}\prod_{\ell=1}^{j-1}(X-t+p\ell)
$$
gives a polynomial $Q_r(X)$ of degree at most $k$, with $Q_r(n)=a_{m,k}(n)$ when $n\ge k+1$ and $n\equiv r\pmod{2p}$. The empty product at $j=1$ equals $1$. Replacing $r$ by $r+p$ keeps the same terms and reverses all signs, so $Q_{r+p}=-Q_r$.

### The first two coefficients

For $h\ge 0$ and any integer $r$, write
$$
K_h(r)=\sum_{\substack{0\le t\le h\\t\equiv r\bmod p}}
(-1)^{(t-r)/p}\binom ht.
$$
The parity convention also applies to negative exponents. Shifting $r$ by $p$ changes the sign of each summand. Changing $t$ to $h-t$ reflects the residue and negates the exponent, which preserves its parity. Pascal's identity splits $\binom{h+1}{t}$ into $\binom ht+\binom h{t-1}$, with binomial coefficients outside their ranges set to zero. The second sum uses index $t-1$ and residue $r-1$, so its parity factor is unchanged. We obtain
$$
K_h(r+p)=-K_h(r),\qquad
K_h(h-r)=K_h(r),\qquad
K_{h+1}(r)=K_h(r)+K_h(r-1).
\tag{2}
$$
The term with $j=k+1$ in (1) supplies the coefficient of $X^k$. Since $\gamma_{k,k+1}=k!$ also holds at $k=0$, this gives
$$
[X^k]Q_r=\frac{K_{k+1}(r)}{p^k}.
\tag{3}
$$
For $k\ge 1$, the coefficient of $X^{k-1}$ from the product with $j=k+1$ uses the sum of the constants $p\ell-t$ over $\ell=1,\ldots,k$. That sum is $p k(k+1)/2-kt$. The weighted numerator sum is
$$
\sum_{\substack{0\le t\le k+1\\t\equiv r\bmod p}}
t(-1)^{(t-r)/p}\binom{k+1}{t}
=(k+1)K_k(r-1).
$$
The term at $t=0$ vanishes. For $t\ge 1$, use $t\binom{k+1}{t}=(k+1)\binom{k}{t-1}$ and set $v=t-1$, so $(t-r)/p=(v-(r-1))/p$. The term with $j=k$ contributes $\gamma_{k,k}K_k(r)/((k-1)!\,p^{k-1})$. Every term with $j\le k-1$ has degree at most $k-2$. Combining the contributions and applying the last identity in (2) gives
$$
\begin{aligned}
[X^{k-1}]Q_r
&=\frac{k(k+1)}{2p^k}
\bigl(pK_{k+1}(r)-2K_k(r-1)-pK_k(r)\bigr)\\
&=\frac{k(k+1)(p-2)}{2p^k}K_k(r-1).
\end{aligned}
\tag{4}
$$
These coefficient formulas include the degree-zero coefficient at $k=1$. The computation uses (3) alone at $k=0$.

### Signs of the signed binomial sums

Write $p=2s+1$ with $s=m/2\ge 1$. For each $h\ge p-1$ the following intervals describe all residues modulo $2p$.

- In an even row $h=2u$, the positive interval is $[u-s,u+s]$ and its translate by $p$ is negative.
- In an odd row $h=2u+1$, the positive interval is $[u-s+1,u+s]$ and its translate by $p$ is negative. The two remaining residues $u-s$ and $u+s+1$ are zero.

For the base row $h=p-1=2s$, each $0\le r<p$ has the sole summand $t=r$, so $K_{p-1}(r)=\binom{p-1}{r}>0$. The shift in (2) supplies the negative interval. Suppose the even row $h=2u$ has the stated signs and write $L=u-s$ and $U=u+s$. For every $L+1\le r\le U$, the two summands in $K_{h+1}(r)$ are positive. At $L$, reflection and the shift in (2) give
$$
K_h(L-1)=K_h(h-(L-1))=K_h(L+p)=-K_h(L).
$$
Hence $K_{h+1}(L)=0$, and $K_{h+1}(U+1)=K_{h+1}(L+p)=0$ as well. The shift gives strict negativity on the translated interior. The two interiors and the two boundary residues exhaust all $2p$ residues.

For the step from row $h+1$ to row $h+2$, at $L+1$ the sum is $K_{h+1}(L+1)+0>0$ and at $U+1$ it is $0+K_{h+1}(U)>0$. At every $L+2\le r\le U$, both summands are positive. This produces the interval $[L+1,U+1]$, which has length $p$, and the shift gives strict negativity on its complement. This proves both descriptions by induction.

### The eventual signs, the least period, and the threshold

If $0\le k\le p-2$, write $n=pq+r$ with $0\le r<p$. Each numerator degree satisfies $j\le k+1<p$. For $r>k+1$ there is no numerator term in that residue, even when $n<k+1$. These classes are therefore identically zero. For $r\le k+1$, the only possible degree is $t=r$ and the contribution with $j=k+1$, after removing $(-1)^q$, has degree $k$ in $q$ with leading coefficient $\binom{k+1}{r}>0$. Every lower $j$ gives smaller degree, so the eventual sign at $pq+r$ is $(-1)^q$. At $k=0$ we can read the whole series directly as $(1+x)/(1+x^p)$, giving
$$
a_{m,0}(pq+r)=
\begin{cases}
(-1)^q,&r=0\ \text{or}\ r=1,\\
0,&2\le r<p.
\end{cases}
$$
At $k=p-2=m-1$ the two zero blocks disappear, and the positive block starts at residue $0$.

If $k=2v+1\ge p-2$, the index $k+1=2(v+1)\ge p-1$ is even. By (3) its positive interval is $[v+1-s,v+1+s]$, with a negative interval shifted by $p$ and no zero coefficients. The starting residue is $\alpha=v+1-s$, including $\alpha=0$ at $k=m-1$.

If $k=2u\ge p-1$, the leading coefficient in (3) is positive on $[u-s+1,u+s]$, negative on the translate by $p$, and zero at precisely $r_-=u-s$ and $r_+=u+s+1$ modulo $2p$. For these two classes use (4). Its prefactor is positive because $k>0$ and $p\ge 3$. For the even row $K_k$, the argument $r_+-1=u+s$ is in the positive interval. Also $(r_--1)+p=u+s$, so $K_k(r_--1)=-K_k(u+s)<0$. Thus $Q_{r_+}$ has degree exactly $k-1$ with positive leading coefficient and $Q_{r_-}$ has degree exactly $k-1$ with negative leading coefficient. In particular, neither class needs a further coefficient. The completed positive interval is $[u-s+1,u+s+1]$, again starting at $\alpha$.

A nonzero polynomial has the sign of its leading coefficient for all sufficiently large positive arguments, as is seen by dividing by its highest power of the argument. There are only $2p$ residue classes, so the maximum of their finitely many thresholds and $k+1$ gives a single threshold for the displayed word. Each such cyclic word has exactly one residue where a positive symbol is preceded by a nonpositive symbol. If $d>0$ is any eventual period, choose an index in each residue beyond both thresholds. Equality of the signs at that index and at its shift by $d$ shows that shift by $d$ preserves the cyclic word. It must fix the unique positive starting residue, so $d\equiv 0\pmod{2p}$. This proves the least-period assertion. When $k\le m-2$, the nonempty zero blocks rule out the two sign blocks at every sufficiently late starting index. This establishes sharpness.

In fact the raw integer sequence is unbounded for every $k\ge 1$. In the small-$k$ range the residue $0$ has degree $k$ and a positive leading coefficient. In the other ranges the positive interior from (3) is nonempty and provides a polynomial of degree $k$ along one residue. Thus the integer sequence fails eventual periodicity also for $k\ge 2p$.

## Falsifier

The identity $a_{2,1}(6q)=2q$ supplies an unbounded progression and defeats every proposed cutoff and period for the printed integer statement. For the contextual sign theorem, the two cancellation residues require strict opposite signs in degree $k-1$. Below $k=m-1$ the persistent zeros exclude a zero-free block of length $2p$. The unique start of the positive block rules out every shift that is not a multiple of $2p$.

## Evidence

The proof in Route gives the result for arbitrary even $m\ge2$ and $k\ge0$. The signed-binomial recurrence and the use of the second coefficient at the cancellation residues are credited to the unpublished GPT Pro argument. An independent algebraic review derived the coefficients in the quotient variable $q=(n-r)/p$, checked the boundary signs and the least period, and worked out $m=2$ at $k=0,1,2$. [Issue #37183](https://github.com/the-omega-institute/trureturing/issues/37183)

Two completed scratch Lean checks used the official Mathlib backend. The first checked the length-weighted ordered binary composition model at $m=2,k=1$, its exact subsequence and nonperiodicity, and separate row-transition, boundary-sign, algebraic factorization and modular period lemmas. In that model parts 1 and 2 are represented by the two Boolean values, and the list of compositions is defined by prepending the first part. The second checked the signed binomial sum, its reflection, antiperiodicity and Pascal recurrence, the full row sign classification and odd-row zero classes, the first moment, and the dominant numerator sign after cancellation. Its application covers the numerator model for $m\le k+1$. The link from the general weighted composition count through the generating series and residue polynomials, and the resulting full eventual sign theorem with least period and sharp threshold, are established by the written proof above. These scratch checks carry no frozen declaration for this conjecture.

Direct exact checks covered $2\le m\le12$ even, $0\le k\le24$ and every residue modulo $2(m+1)$. They compared 2,400 residue polynomials, including 114 cancellations resolved at the second coefficient, and checked 322 zero classes over the tested ranges.

## Triage

The sign theorem settles the contextual reading and determines the full eventual word. The printed claim for the integer values is false. The least eventual period of the signs is $2p$ even when the eventual word has zeros. For the two zero-free blocks the sharp weight threshold is $m-1$.

## ASSUMED-UNVERIFIED

An author-issued correction, completeness of the literature screen and publication priority remain unverified. [Source note](../Library/Asymptotics/gawronulas2024compositions.md)
