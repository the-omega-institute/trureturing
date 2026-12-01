---
slug: merca-schmidt-degenerate-lambert-inverse
bibkey: mercaschmidt2020factorization
doi: 10.1007/s11139-018-0095-7
url: https://arxiv.org/abs/1712.00611v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/OrdinaryEulerProduct
---

# Merca–Schmidt's degenerate Lambert inverse

## Problem

Merca and Schmidt's equation (5) in Remark 2.7 and Schmidt's later Conjecture 2.26, equation (10), assert the same inverse-entry identity for every $1\le k\le n$. The entry $(58,1)$ is $613{,}767$, while the printed right-hand side is $613{,}766$. [Merca–Schmidt, arXiv:1712.00611v1, pp. 8–9](https://arxiv.org/pdf/1712.00611v1#page=8) · [Schmidt, arXiv:2209.12287v1, printed p. 31](https://arxiv.org/pdf/2209.12287v1#page=48) · [Issue #37525](https://github.com/the-omega-institute/trureturing/issues/37525)

Work with formal power series, and write
$$
 C(q)=(q;q)_\infty=\prod_{j\ge1}(1-q^j),\qquad
 p(t)=[q^t]C(q)^{-1}.
$$
Expanding each factor $(1-q^j)^{-1}=\sum_{r\ge0}q^{jr}$ counts ordinary partitions by the multiplicity of each part $j$. The reciprocal series has constant term $p(0)=1$, from the empty partition. We set $p(t)=0$ for $t<0$, as for any negative-degree coefficient of a formal power series. The $k$-th input contributes $a_k q^k/(1-q^{2k+1})$ to $L_a(1,0,2,1;q)$. Thus the matrix $S$ sending $(a_k)$ to the coefficients of $C(q)L_a(1,0,2,1;q)$ has entries
$$
 S_{n,k}=[q^{n-k}]\frac{C(q)}{1-q^{2k+1}}\qquad(n,k\ge1).
$$
These entries vanish when $n<k$, and $S_{k,k}=1$. Every finite leading square block is invertible by forward substitution, and these inverses agree on overlapping leading blocks. The formula therefore specifies one lower triangular inverse $S^{-1}$.

The conjecture asserts $(S^{-1})_{n,k}=R(n,k)$ where
$$
 \begin{aligned}
 R(n,k)={}&p(n-k)-
   \sum_{\substack{1\le i\le n\\ 2i+1\mid n-i}}
        p\!\left(\frac{n-i}{2i+1}-k\right)\\
 &+\sum_{m=2}^n
   \sum_{\substack{1\le i\le n\\ a_m(2i+1)\mid n-a_mi-b_m}}
        p\!\left(\frac{n-a_mi-b_m}{a_m(2i+1)}-k\right),
 \end{aligned}
$$
where $a_m=p(m+1)$ and $b_m=p(m-1)$ in this display. Each printed congruence gives the matching divisibility restriction. Terms enter only when the quotient is an integer, and a negative partition argument then gives zero.

## Motivation

The frozen module `D5.S3.Combinatorics.Partitions.OrdinaryEulerProduct` identifies the ordinary partition series with the reciprocal Euler product in `partitionSeries_eq_euler_inverse`. The Lambert-series matrix uses precisely this product for coefficient multiplication. The inverse also depends on the shifted divisibility relation of the Lambert columns. [Ordinary Euler product](../D5/S3/Combinatorics/Partitions/OrdinaryEulerProduct.lean)

## Gap

The subtracted and added terms of the conjecture have different congruence gates. The source comparison requires integer evaluation of both sums and an independent coefficient calculation of the inverse. The replacement formula must apply at every pair $1\le k\le n$, including the first row and column. The earlier weighted exceptional-row list includes row 58, and its correction at weight one must be evaluated in the original indices.

## Route

**Theorem.** For every $1\le k\le n$,
$$
 \boxed{\displaystyle
 (S^{-1})_{n,k}=\sum_{d\mid 2n+1}
      \mu\!\left(\frac{2n+1}{d}\right)
      p\!\left(\frac{d-1}{2}-k\right).}
$$
Here $\mu(1)=1$, $\mu(m)=0$ if a prime square divides $m$, and otherwise $\mu(m)=(-1)^s$ when $m$ has $s$ distinct prime factors.

**Proof.** Put $b_m=[q^m]L_a(1,0,2,1;q)$. The expansion in column $j$ has powers $q^{j+r(2j+1)}$ for $r\ge0$, and
$$
 2\big(j+r(2j+1)\big)+1=(2j+1)(2r+1).
$$
The divisors $d>1$ of $2m+1$ are all odd. Each gives exactly one pair $j=(d-1)/2\ge1$, $r=((2m+1)/d-1)/2\ge0$, and conversely. Define $A(2j+1)=a_j$ for $j\ge1$, $A(1)=0$, and $B(2m+1)=b_m$ for $m\ge0$. The constant coefficient $b_0=0$ gives $B(1)=0$. Then $B(M)=\sum_{d\mid M}A(d)$ for every positive odd $M$, including $M=1$. Reversing the finite sums yields
$$
 \sum_{d\mid M}\mu(M/d)B(d)
 =\sum_{e\mid M}A(e)\sum_{u\mid M/e}\mu(u)
 =A(M).
$$
The inner sum equals $\prod_{\ell\mid M/e,\ \ell\ {\rm prime}}(1-1)$, with the empty product equal to one. Finally, if $y_k=[q^k]C(q)L_a(1,0,2,1;q)$, multiplication by $C^{-1}$ gives
$$
 b_m=\sum_{k=1}^m p(m-k)y_k.
$$
Substituting this expression into the inversion identity gives the displayed entry formula. The divisor $d=1$ contributes $p(-k)=0$. The divisor $d=2k+1$, when present, contributes a term with $p(0)=1$. In particular, the diagonal equals one and the case $n=k=1$ is covered. Every sum used to recover $a_n$ has indices at most $n$.

### Relation to earlier inverse theorems

Theorem 2.27 in Schmidt’s dissertation uses equal numerator and denominator exponents in its Lambert-series input. Its matrix ansatz is
$\sum_{d\mid M}[z^{d-K}]\mathcal C(z)^{-1}\gamma(M/d)$ for row $M$ and column $K$. The four parameters of Conjecture 2.26 give unequal exponents. A change of variables supplies the equal-exponent input. The earlier Merca–Schmidt Theorem 3.1 gives the same divisor convolution, and their 2017 Theorem 3.3 for ordinary Lambert series also provides the calculation. [Schmidt, Theorem 2.27, pp. 31–32](https://arxiv.org/pdf/2209.12287v1#page=48) · [Merca–Schmidt, Theorem 3.1, pp. 10–11](https://arxiv.org/pdf/1712.00611v1#page=10) · [Merca–Schmidt, *New Factor Pairs*, Theorem 3.3, pp. 10–11](https://arxiv.org/pdf/1706.02359#page=10)

To see the specialization, put $\mathcal C(z)=C(z^2)$ and form $G(z)=\sum_{j\ge1}a_j z^{2j+1}/(1-z^{2j+1})$. The odd-degree part of $G$ is $z L_a(1,0,2,1;z^2)$, because its $j$-th term retains precisely the odd multiples of $2j+1$. Multiplying by the even series $\mathcal C(z)$ preserves parity. Consequently $[z^{2k+1}]\mathcal C(z)G(z)=y_k$ for $k\ge1$, and its coefficient at degree 1 is zero. Use the coefficient operator in the proof of Theorem 2.27 with the exponent $\alpha j+\beta=2j+1$ and $\gamma=\mu$. To describe $G$ in the $\alpha j-\beta$ notation of the referenced equation (9), use $(\alpha,\beta)=(2,1)$ and the input $g(1)=0,\ g(j+1)=a_j$ for $j\ge1$. Both indexings give the same coefficient operator on $G$. The sum $\widetilde\gamma(u)=\sum_{v\mid u}\mu(v)$ equals $[u=1]$. Set the formal $a_0$ to zero, or restrict the divisor input to $d=2j+1\ge3$, so the congruent divisor $1$ supplies no spurious input. At odd $M$ all $d\mid M$ are odd, and $[z^{d-K}]\mathcal C(z)^{-1}$ vanishes for even $K$. At $M=2n+1,\ K=2k+1$ it gives $p((d-1)/2-k)$. Thus the odd block of the earlier coefficient operator is exactly the displayed inverse. The same substitution in the ordinary theorem uses input supported on odd indices at least 3.

The coefficient extraction defining the forward matrix follows directly from the factorization on p. 8 of the Merca–Schmidt preprint and from the same coefficient argument in Schmidt’s dissertation. The printed hypotheses of Merca–Schmidt Theorem 2.5 and Schmidt Theorem 2.24 impose $1\le\beta<\alpha$, which excludes $(\alpha,\beta)=(1,0)$. Their proofs identify columns by the $k$-th input, as used here. [Merca–Schmidt, Theorem 2.5 and Remark 2.7](https://arxiv.org/pdf/1712.00611v1#page=6) · [Schmidt, Theorem 2.24, p. 30](https://arxiv.org/pdf/2209.12287v1#page=47)

The later published *Catalog* reviews the same classical and equal-exponent divisor-convolution formulas in §2.4. The Georgia Tech deposit repeats the conjectured equation and Theorem 2.27. A bounded search through references, citing works and targeted title and abstract searches found the earlier general theorems above and no explicit earlier statement of this unweighted $(58,1)$ discrepancy or the identical formula in its original indices. The general theorems therefore receive credit for the inverse mechanism and its consequence. Priority for the explicit witness and formula remains undetermined. The Ramanujan Journal publisher preview gives the article metadata, but its version-of-record text was inaccessible for equation comparison. The counterexample applies to the cited arXiv versions and the checked Georgia Tech deposit. [Published *Catalog*, §2.4](https://combinatorialpress.com/article/ojac/vol21/a-catalog-of-interesting-and-useful-lambert-series-identities.pdf#page=8) · [Georgia Tech dissertation](https://hdl.handle.net/1853/67248) · [OpenCitations forward references](https://opencitations.net/index/api/v2/citations/doi:10.1007/s11139-018-0095-7) · [Journal landing page](https://doi.org/10.1007/s11139-018-0095-7)

## Falsifier

Let $e(t)=[q^t]C(q)$. From the defining product through degree 57 the nonzero coefficients, listed as $(t,e(t))$, are
$$
 (0,1),(1,-1),(2,-1),(5,1),(7,1),(12,-1),(15,-1),
 (22,1),(26,1),(35,-1),(40,-1),(51,1),(57,1).
$$
In the first inverse column $x_n=(S^{-1})_{n,1}$, the equation $Sx=(1,0,\ldots)^{\mathsf T}$ gives
$$
 x_1=1,\qquad x_n=-\sum_{j=1}^{n-1}x_j
          \sum_{r=0}^{\lfloor(n-j)/(2j+1)\rfloor}e(n-j-r(2j+1)).
$$
This recurrence gives $\sum_{j<58}S_{58,j}x_j=-613{,}767$, hence $x_{58}=613{,}767$. The code below computes this column from the forward matrix independently of the theorem.

The Möbius formula gives the same result. Since $117=3^2\cdot13$, its positive divisors and their contributions are

| $d$ | $\mu(117/d)$ | $(d-1)/2-1$ | Contribution |
|---:|---:|---:|---:|
| 1 | 0 | $-1$ | 0 |
| 3 | 1 | 0 | 1 |
| 9 | $-1$ | 3 | $-3$ |
| 13 | 0 | 5 | 0 |
| 39 | $-1$ | 18 | $-385$ |
| 117 | 1 | 57 | $614{,}154$ |

In the subtracted sum let $r=(58-i)/(2i+1)$. The identity $117=(2i+1)(2r+1)$ gives the complete list of admissible pairs $(i,r)=(1,19),(4,6),(6,4),(19,1),(58,0)$. Their terms are $p(18),p(5),p(3),p(0),p(-1)$, totaling $385+7+3+1+0=396$.

In the added sum write $a=p(m+1)$, $b=p(m-1)$, and $r=(58-ai-b)/(a(2i+1))$. A nonzero term requires $r\ge1$, so $58=ai+b+a(2i+1)r\ge4a+b$. The partition numbers are nondecreasing by the injection adding a part of size one. For $m\ge6$, $a\ge p(7)=15$, which already gives $4a>58$. For $m=3,4,5$, the respective pairs $(a,b)=(5,2),(7,3),(11,5)$ fail $a\mid 58-b$. For $m=2$, $(a,b)=(3,1)$ and the equation becomes $39=(2i+1)(2r+1)$. With $i,r\ge1$, the pairs $(i,r)=(1,6),(6,1)$ give $p(5)+p(0)=8$. The additional congruent pair at $m=2,\ i=19$ has $r=0$ and gives zero. The printed expression is therefore
$$
 p(57)-396+8=614{,}154-396+8=613{,}766.
$$
The actual entry exceeds it by one. The $p(0)$ terms in the two printed sums cancel at weight one, while the true term with $d=3$ contributes $p(0)$.

### The earlier weighted correction

Merca and Schmidt already list row 58 among the rows requiring a polynomial correction for the family with denominator $1-wq^{2j+1}$. They write the two sums with weight $w^i$ and an additional $p_{n,k}(w)$. The list specifies affected rows. Evaluation of the correction at $w=1$ needs a column calculation. [Merca–Schmidt, p. 9](https://arxiv.org/pdf/1712.00611v1#page=9)

For the weighted matrix, define $B_w(2m+1)=[q^m]\sum_{j\ge1}a_jq^j/(1-wq^{2j+1})$. The same affine reindexing gives the divisor convolution over $\mathbb Z[w]$:
$$
 B_w(M)=\sum_{d\mid M} A(d)W(M/d),\qquad W(t)=w^{(t-1)/2}\quad(t\text{ odd}).
$$
On the odd positive integers its inverse kernel $H$ satisfies $H(1)=1$ and
$$
 H(t)=-\sum_{\substack{e\mid t\\ e>1}} W(e)H(t/e)\qquad(t>1).
$$
Convolving with $H$ recovers $A$, by associativity of finite divisor sums and $W*H=\delta_1$. For row 58, the potentially nonzero partition factors can only come from $t=117/d\in\{1,3,9,13,39\}$, since $t=117$ has $d=1$. The recurrence gives
$$
 H(3)=-w,\quad H(9)=w^2-w^4,\quad H(13)=-w^6,\quad H(39)=2w^7-w^{19}.
$$
Indeed $H(9)=-[wH(3)+w^4]$, and $H(39)=-[wH(13)+w^6H(3)+w^{19}]$. The actual weighted row is therefore
$$
 p(58-k)-wp(19-k)+(w^2-w^4)p(6-k)-w^6p(4-k)
 +(2w^7-w^{19})p(1-k).
$$
In the weighted printed expression, the signed contributions with positive quotient are $-wp(19-k)-w^4p(6-k)-w^6p(4-k)-w^{19}p(1-k)$ and $wp(6-k)+w^6p(1-k)$, respectively. The exact additive correction to that expression, for $1\le k\le58$, is
$$
 (w^2-w)p(6-k)+(2w^7-w^6)p(1-k).
$$
In column 1 this is $7w^2-7w+2w^7-w^6$. At $w=1$ the correction becomes $p(1-k)=[k=1]$ throughout row 58. This calculation identifies the column and the surviving value in the earlier weighted exception.

## Evidence

The following exact-integer calculation gives the inverse column by forward substitution and evaluates the printed expression using the literal congruence gates. The written proof and reproducible arithmetic are also available in the issue. [Issue #37525](https://github.com/the-omega-institute/trureturing/issues/37525) · [Written proof](https://github.com/the-omega-institute/trureturing/issues/37525#issuecomment-7310752038)

In the reciprocal product, adding an allowed part $j$ updates the partition array in ascending degree. This implements $p_j(t)=p_{j-1}(t)+p_j(t-j)$ with $p_0(t)=[t=0]$ and zero entries at negative degrees. Multiplication by $1-q^j$ updates the Euler-product array in descending degree and thus uses both old coefficients for each subtraction. Degrees above the cutoff contribute nothing to the computations.

~~~python
n, k = 58, 1

p = [1] + [0] * (n + 1)
for part in range(1, n + 2):
    for degree in range(part, n + 2):
        p[degree] += p[degree - part]

euler = [1] + [0] * (n - 1)
for part in range(1, n):
    for degree in range(n - 1, part - 1, -1):
        euler[degree] -= euler[degree - part]

def entry(row, col):
    step = 2 * col + 1
    return sum(euler[row - col - shift]
               for shift in range(0, row - col + 1, step))

column = [0, 1]
for row in range(2, n + 1):
    column.append(-sum(entry(row, col) * column[col]
                       for col in range(1, row)))

def gated_partition(numerator, denominator):
    quotient, remainder = divmod(numerator, denominator)
    if remainder == 0 and quotient >= k:
        return p[quotient - k]
    return 0

subtract = sum(gated_partition(n - i, 2*i + 1)
               for i in range(1, n + 1))
add = sum(gated_partition(n - p[m + 1]*i - p[m - 1],
                          p[m + 1]*(2*i + 1))
          for m in range(2, n + 1) for i in range(1, n + 1))

assert (p[0], p[3], p[5], p[18], p[57]) == (1, 3, 7, 385, 614154)
assert (p[n - k], subtract, add) == (614154, 396, 8)
assert column[n] == 613767
assert column[n] - (p[n - k] - subtract + add) == 1
~~~

## Triage

The identity in the two pinned texts and the Georgia Tech dissertation deposit is false. The odd-divisor formula is proved for the complete original unweighted domain, and the polynomial calculation proves the exact correction to the weighted expression in row 58. Classical Möbius inversion and the earlier Merca–Schmidt factorization theorems supply the general mechanism. The authors' own weighted row list anticipates the exceptional row. For the specific witness, issue #37525 credits the candidate to a GPT Pro search and the independent recomputation to the coordinator, with the full written proof and attribution checked in a separate source review. [Bibliographic and credit note](../Library/Algebra/mercaschmidt2020factorization.md) · [Issue #37525](https://github.com/the-omega-institute/trureturing/issues/37525)

## ASSUMED-UNVERIFIED

Priority for the explicit counterexample and identical formula in the original indices remains undetermined. The publisher's version of record was inaccessible for equation comparison. The universal inverse and weighted row formula have written proofs. Repository formalization of these formulas remains open. The calculation establishes a witness at $(58,1)$ without a minimality claim. Other shifted Lambert families require their own verification.
