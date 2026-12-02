---
slug: feldman-2026-zeta-tail-partial-quotients
bibkey: feldman2026anomalous
doi: 10.48550/arXiv.2607.04077
url: https://arxiv.org/html/2607.04077v1#S6.I2.i1
triage: theorem
motivation_gids:
  - D5/S1/Depth/ContinuedFractions/GaussInverseStep
  - D5/S1/Recurrence/PellCompanionGcd
---

# Feldman §6.3(1) and the actual partial quotients of the half-tail square root

## Problem

For $N\ge1$ an integer, let $S_N=\sum_{j=1}^{N}j^{-3}$,
$R_N=\zeta(3)-S_N=\sum_{j>N}j^{-3}$ and $g(N)=\sqrt{R_N/2}$.
Let $Q_0=Q_1=1$, $Q_{j+2}=2Q_{j+1}+Q_j$ and
$N_k=(Q_{2k+1}-1)/2$. Section 6.3(1) asks whether for every integer
$k\ge1$ the first two positive-index partial quotients of the actual
regular continued fraction of $g(N_k)$ are $Q_{2k+1}$ and $2Q_{2k+1}$.
[#36631](https://github.com/the-omega-institute/trureturing/issues/36631)

Conjecture 4.1 gives the pattern in (11) for “The formal continued fraction
of $g(N)=\sqrt{R_N/2}$”. Equation (12) singles out
$\operatorname{PQ}_1(g)|_{N_k}=2N_k+1=Q_{2k+1}$ and
$\operatorname{PQ}_2(g)|_{N_k}=4N_k+2=2Q_{2k+1}$. Section 6.3(1) asks
about the actual floors and identifies $k=1$ ($M_k=5$) as the smallest
index. Here $P_0=0$, $P_1=1$, $P_{j+2}=2P_{j+1}+P_j$,
$Q_0=Q_1=1$, $Q_j=P_j+P_{j-1}$ for $j\ge1$,
$N_k=(Q_{2k+1}-1)/2$ and $M_k=P_{2k+1}$ for $k\ge1$.
The $Q_j$ are the companion Pell numbers $1,1,3,7,17,41,\ldots$.
[Conjecture 4.1](https://arxiv.org/html/2607.04077v1#S4.Thmtheorem1)
· [§6.3(1)](https://arxiv.org/html/2607.04077v1#S6.I2.i1)
· [Library note](../Library/Asymptotics/feldman2026anomalous.md)

## Motivation

The first two positive-index quotients of $g(N_k)$ are the input to the
paper’s Gosper calculation for $1/\sqrt{R_{N_k}}=1/(\sqrt{2}\,g(N_k))$.
They can be recovered by exact floor comparisons once a rational enclosure
determines the third complete quotient. The Pell recurrence then selects
the paper’s indices from a bound valid for all $N\ge2$.

## Gap

ArXiv v1 gives the Laurent-series prediction and asks for the first two
actual floors at the Pell indices. Feldman’s separately published Lean
archive v1.1 proves both actual floors for every natural $k\ge3$
($N_k\ge119$) in `ZetaPell.prop_gcf`. Its two conclusions are
$\operatorname{PQ}_1(g(N_k))=Q_{2k+1}$ and
$\operatorname{PQ}_2(g(N_k))=2Q_{2k+1}$, with each quotient computed by
successive reciprocals and integer floors. The $k\ge1$ version with
`sorry` is inside a block comment. The cases $k=1,2$ ($N=3,20$) fall
outside the named theorem. Feldman’s `phiEM_lt_Rtail` and `Rtail_upper`
already imply those floors by splitting the tail at $m=5$ and $m=20$,
respectively, and comparing rational endpoints. They also give the $N=1$
prefix by splitting at $m=4$. The literature note gives the three
comparisons. The proof below gives a separate elementary argument for the
actual three-floor prefix for every $N\ge2$, with a separate value at $N=1$.
[ArXiv v1 §6.3(1)](https://arxiv.org/html/2607.04077v1#S6.I2.i1)
· [Author’s archive v1.1](https://doi.org/10.5281/zenodo.21970026)
· [Pinned declaration](https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L2014-L2035)
· [Author’s build and axiom audit](https://github.com/DavidVFeldman/zeta3-pell-cf/actions/runs/31970503489)
· [Exact comparisons from the archived bounds](../Library/Asymptotics/feldman2026anomalous.md#public-formalization-and-search-scope)

## Route

### Rational telescoping

Set $t=2N+1$. The normalization enters before the tail estimate.
Splitting the convergent reciprocal-cube series for $\zeta(3)$ after its
first $N$ terms gives
$H(t)=g(N)^2=(\zeta(3)-S_N)/2=\frac12\sum_{j\ge0}(N+j+1)^{-3}$.
The factor $1/2$ gives $H(t)-H(t+2)=1/(2(N+1)^3)=4/(t+1)^3$.
Use the two rational functions

$$
L(t)=t^{-2}-t^{-4}+\frac{7}{3t^6}-\frac{31}{3t^8},
\qquad
U(t)=L(t)+\frac{381}{5t^{10}}.
$$

Write $w=(t+1)^2$. Clearing denominators gives

$$
\frac{4}{(t+1)^3}-L(t)+L(t+2)
=\frac{4(1143w^4+672w^3+190w^2-24w+3)}
       {3t^8(t+1)^3(t+2)^8},
$$

$$
U(t)-U(t+2)-\frac{4}{(t+1)^3}
=\frac{4(76650w^5+144073w^4+67240w^3+4510w^2+150w-15)}
       {15t^{10}(t+1)^3(t+2)^{10}}.
$$

For $t>0$ the denominators are positive and $w>1$ gives
$190w^2-24w>0$ and $150w-15>0$. Sum the two inequalities over
$t,t+2,\ldots,t+2m$. The three telescoping endpoints tend to zero
for $L$, $H$ and $U$. Each sum of gaps is bounded below by its strictly
positive first gap, so $L(t)<H(t)<U(t)$ for every natural $N$.
At $N=0$ this gives $-8<H(1)<341/5$.

### Floor window

For $x>0$ define

$$
G_t(x)=\left(\frac{1+2tx}{t+(2t^2+1)x}\right)^2
=\left(\frac{1}{t+1/(2t+1/x)}\right)^2.
$$

The derivative of the unsquared ratio is
$-1/(t+(2t^2+1)x)^2$. Thus $G_t$ is continuous and strictly decreasing
for positive $t$ and $x$. Whenever $H(t)=G_t(x)$ with $x>1$,
$0<g(N)<1$, $1/g(N)=t+1/(2t+1/x)$, and
$1/(1/g(N)-t)=2t+1/x$. Therefore the successive floors are
$0,t,2t,\lfloor x\rfloor$.

For $t\ge5$ put $a=6t/19$ and $y=t^2$. The numerator of $G_t(a)-U(t)$
over $15y^5(12y+25)^2$ is

$$ P_0(y)=10695y^3-93467y^2-588925y-714375. $$

The numerator of $L(t)-G_t(a+2/t)$ over $3y^4(12y^2+101y+38)^2$ is

$$ P_2(y)=2193y^4-16049y^3-295103y^2-227848y-44764. $$

Here $P_0(25)=93255000$ and $P_2(25)=415694661$. Dividing by the
respective leading powers $y^3,y^4$ gives increasing functions on
$y>0$, since every remaining nonconstant term is a negative
multiple of an inverse power. Consequently $G_t(a)>H(t)>G_t(a+2/t)$.
There is a unique $x$ in $(a,a+2/t)$ with $H(t)=G_t(x)$ and
$a\ge30/19>1$.

The next integer strictly above $a$ lies $(19-(6t\bmod 19))/19$ away.
For $t\ge39$ this is at least $1/19>2/t$. For odd $5\le t\le37$,
the minimum of $t(19-(6t\bmod 19))$ after excluding $t=9$ is $40$,
at $t=5$, so the window still lies below the next integer. At $t=9$
the product is $27$ and the window crosses $3$. The sharper comparison
$L(9)-G_9(3)=106181/3558586331628>0$ gives $54/19<x<3$.
Thus $\lfloor x\rfloor=\lfloor6t/19\rfloor$ for every odd $t\ge5$,
including $N=4$ ($t=9$), whose third quotient is $2$.

### The smallest positive index

For the written integral argument at $N=1$, put $S=\sum_{j=2}^{12}j^{-3}$. Integrating the decreasing
function $u^{-3}$ from $13$ and from $12$ to infinity bounds the
omitted tail strictly on both sides. The comparisons are

$$
G_3(2)=\frac{169}{1681}<\frac{S+1/338}{2}
<H(3)<\frac{S+1/288}{2}<\frac{49}{484}=G_3(1).
$$

The first and last gaps are respectively
$4537069156762673/12102193472713344000$ and $3090895543/42600007296000$.
Thus $1<x<2$ and the actual prefix is $[0;3,6,1]$.
The Lean proof of `zeta_tail_prefix` obtains the same interval by splitting
half of the four reciprocal cubes at indices $2,3,4,5$ from $H(3)$ and
applying the general strict rational enclosure at $N=5$ to the remaining
half-tail. These bounds and the intermediate-value argument occur inside
the $N=1$ branch of the all-index proof.

The recurrence for $Q_j$ makes every $Q_j$ odd and gives
$Q_{2k+1}\ge Q_3=7$ for $k\ge1$. Thus $N_k\ge3$ and $t=Q_{2k+1}$
in the general formula. The first two positive-index quotients are
$Q_{2k+1}$ and $2Q_{2k+1}$, and the third is
$\lfloor6Q_{2k+1}/19\rfloor$. At $k=1,2$ the actual prefixes are
$[0;7,14,2]$ and $[0;41,82,12]$.

## Falsifier

Either wrong positive-index floor at any $k\ge1$ falsifies the source
proposition. For the stronger all-index result with $N\ge2$, a third complete quotient outside
$[\lfloor6(2N+1)/19\rfloor,\lfloor6(2N+1)/19\rfloor+1)$, or a mismatch
in either of the first two floors, refutes the claimed prefix. For a literal
all-positive-$N$ reading of (11) as actual floors, $N=1$ is a
counterexample because its third floor is $1$ and $\lfloor18/19\rfloor=0$.

## Evidence

The stronger theorem in #36631 states the actual prefix
$[0;2N+1,4N+2,\lfloor(12N+6)/19\rfloor]$ for all integer $N\ge2$,
and gives $[0;3,6,1]$ at $N=1$. The first two and third entries are
computed by successive reciprocals and integer floors after the initial zero.
The exact two-floor Pell statement is
`D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.pell_zeta_tail_prefix`.
The all-index result, which also supplies the Pell head and third floor by
substitution, is
`D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.zeta_tail_prefix`.

The rational identities, polynomial values, finite residue test and
small-index comparisons have exact arithmetic checks. Telescoping
and the decreasing fractional-linear map yield the universal claim
in the written proof. The source and formalization inspection is
recorded in the literature note.
[Lean statements and proof](../Blueprint/D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion.md)
· [Library note](../Library/Asymptotics/feldman2026anomalous.md)

## Triage

Tier 1, theorem. In arXiv v1, equation (11) of Conjecture 4.1 predicts the
formal prefix $[0;2N+1,4N+2,\lfloor(12N+6)/19\rfloor]$ for $g(N)$.
Equation (12) specializes the first two positive-index entries at $N=N_k$
to $Q_{2k+1}$ and $2Q_{2k+1}$. Section 6.3(1) asks for those actual Pell-index
floors for $k\ge1$. The author’s v1.1 Lean archive proves both floors for
$k\ge3$ in `ZetaPell.prop_gcf`. Its tail bounds give the first two cases
by the exact comparisons cited above.

The actual prefix for every integer $N\ge2$ is
$[0;2N+1,4N+2,\lfloor(12N+6)/19\rfloor]$, which gives the Pell-index
equalities for every $k\ge1$. At $N=1$ the actual prefix is $[0;3,6,1]$.
The formal third entry from (11) at $N=1$ is $\lfloor18/19\rfloor=0$.

## ASSUMED-UNVERIFIED

Later quotients and publication priority remain unverified.
