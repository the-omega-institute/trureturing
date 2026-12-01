---
slug: eliahou-et-al-buchweitz-universal-realization
bibkey: eliahou2023buchweitz
doi: 10.1007/s00574-022-00322-8
url: https://arxiv.org/abs/2011.09187v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/NathansonProblem15
  - D5/S3/Arith/Additive/NumericalSemigroupRealizability
---

# Universal realization of Buchweitz sets

## Problem

Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio ask in Question
4.3 whether every finite $T\subseteq\{2,3,\ldots\}$ is the Buchweitz set of
a finite subset of $\mathbb N_0$, and more specifically of a numerical
semigroup gapset. For $n\ge1$, let $nA$ be the set of sums of exactly
$n$ elements of $A$, with repetitions allowed. Define

$$
\beta_A(n)=|nA|-(2n-1)(|A|-1),\qquad
\mathcal B(A)=\{n\ge2:\beta_A(n)>0\}.
$$

A numerical semigroup is a cofinite additive submonoid of $\mathbb N_0$,
and its gapset is its complement in $\mathbb N_0$.
[Definition 1.1, Notation 1.2 and Question 4.3](https://arxiv.org/pdf/2011.09187v2)

**Theorem.** For every finite $T\subseteq\{2,3,\ldots\}$, including
$\varnothing$, there are infinitely many depth-two numerical semigroups
whose gapsets $G$ satisfy $\mathcal B(G)=T$. Each gapset also supplies a
finite subset of $\mathbb N_0$ for the general form of the question.

## Motivation

The Buchweitz criterion obstructs a numerical semigroup from being
Weierstrass when its gapset has positive excess at some $n\ge2$. Question
4.3 asks which locations of those violations can occur together. The
motivation modules concern prescribed intervals in iterated sumsets and
the realization of cofinite additive submonoids. The construction below
counts the iterated sums of the gapset itself.
[Literature note](../Library/Semigroups/eliahou2023buchweitz.md)

## Gap

The source gives families with particular Buchweitz sets. The general
question requires one witness for each finite target and a sign proof
at every $n\ge2$ using that witness's own genus. Kravitz's relative-order
theorems for freely chosen sets compare their iterated sumset sizes.
The gapset form of Question 4.3 fixes the comparison to
$(2n-1)(|G|-1)$ and requires the complement of $G$ to be an additive
submonoid.
[Original question](https://arxiv.org/pdf/2011.09187v2#page=12) ·
[Kravitz, Theorems 1.1–1.2](https://arxiv.org/pdf/2412.18598v3)

## Route

### Choose the multiplicities

Fix a finite $T\subseteq\{2,3,\ldots\}$. Put

$$
N=\max(\{2\}\cup T),\qquad M=\operatorname{lcm}(3,5,\ldots,2N-1).
$$

Set $p(1)=1$. For $2\le n\le N$, put $p(n)=1$ if $n\in T$ and
$p(n)=1-M$ otherwise. Set $\delta_n=p(n)-p(n-1)$ for $2\le n\le N$ and
define

$$
C=2+2NM,\qquad
W_n=\frac{2NM+\delta_n}{2n-1}-1\quad(2\le n\le N),\qquad W_{N+1}=0.
$$

Since $\delta_n\in\{-M,0,M\}$ and $2n-1$ divides $M$, each $W_n$ is an
integer. Also,

$$
\frac{(2N-1)M}{2n-1}\le W_n+1\le\frac{(2N+1)M}{2n-1}.
$$

The lower bound is at least $M$, so $W_n$ is nonnegative. For
$2\le n<N$ the lower bound for $W_n+1$ is at least the upper bound for
$W_{n+1}+1$ because

$$
(2N-1)(2n+1)-(2N+1)(2n-1)=4(N-n)\ge0.
$$

Thus $W_2\ge\cdots\ge W_N\ge W_{N+1}$. Write $W=W_2$ and choose
$j_1,\ldots,j_W\in[2,N]$ with exactly $W_j-W_{j+1}$ entries equal to
$j$ for each $2\le j\le N$. These counts telescope to $W$, and exactly
$W_n$ entries satisfy $j_h\ge n$. All intervals denote inclusive
integer intervals.

Put $k=W+4$ and $d=C-2(k-1)$. Since $\delta_2\le0$, we have
$W+1\le 2NM/3$. Consequently

$$
d=2NM-2(W+1)-2\ge 2NM/3-2\ge 2,
$$

where $N\ge2$ and $M\ge3$ also hold for $T=\varnothing$.

### Construct a depth-two gapset

Let $R=2N-1$ and $b=2R+1$. Choose any integer $a\ge (W+1)b$ and set

$$
L=(R+1)a,\qquad m=L+d,\qquad D=L+m-2,\qquad f=D+1.
$$

Define

$$
x_h=(R+1-j_h)a+hb\quad(1\le h\le W),\qquad
F=\{0,a,a+1,a+2\}\cup\{x_h:1\le h\le W\}.
$$

Each high point $x_h$ has residue $hb<a$ modulo $a$. Its quotient is
between $N$ and $R-1$, so $L/2\le x_h\le Ra-1<L-1$. The four low
points are distinct and lie below $L/2$ since $N\ge2$ and $a\ge b>2$.
The high residues are distinct, hence $|F|=k$ and $F\subseteq[0,L-2]$.

Set $A=F\cup[L,D]$ and reflect it to obtain

$$
G=f-A=[1,m-1]\cup(f-F),
$$

where $f-X=\{f-x:x\in X\}$. The reflected points lie in $[m+1,f]$,
and $f\in G$ because $0\in F$. The complement $S=\mathbb N_0\setminus G$
contains $0$, $m$, and every integer greater than $f$. Its least
positive member is $m$. Any sum of two positive members of $S$ is at
least $2m>f$ since $m=L+d$. Thus $S$ is additively closed and cofinite.
It has multiplicity $m$, Frobenius number $f$, and conductor $f+1=L+m$.
As $m<f+1\le2m$, its depth $\lceil(f+1)/m\rceil$ is two. Its genus is
$|G|=m-1+k$.

### Count the sums below $L$

Write $H(n)=|nF\cap[0,L-1]|$ for $n\ge1$. Since each high point is
at least $L/2$ and all members of $F$ are nonnegative, a sum below $L$
uses at most one high point, even with repetitions.

If a sum uses $i$ nonzero low points, those terms contribute the
interval $[ia,ia+2i]$. Indeed $i$ choices from $\{0,1,2\}$ give every
integer from $0$ to $2i$. To form an integer $u$ in that range, use
$\lfloor u/2\rfloor$ twos, $u\bmod 2$ ones and zeros for the remaining
choices. Unused slots of the $n$-term sum are filled by $0\in F$.

With no high point, the intervals contributing below $L$ are

$$
[ia,ia+2i]\qquad(0\le i\le\min(n,R)).
$$

With the high point $x_h$, they are

$$
[x_h+ia,x_h+ia+2i]\qquad(0\le i\le\min(n-1,j_h-1)).
$$

For these indices every quotient on division by $a$ is at most $R$. The
residues in the first group lie in $[0,b-1]$. In the group for $h$
they lie in $[hb,(h+1)b-1]$, since $2i\le2R=b-1$. All those residues
are below $a$ by the choice of $a$, so each listed interval stays
below $L$. A larger $i$ would make the starting point at least
$(R+1)a=L$. Within a group different $i$ give different quotients.
Distinct groups use disjoint residue intervals. Thus all the listed
intervals are disjoint, and each has length $2i+1$. Summing gives

$$
H(n)=(\min(n,R)+1)^2+\sum_{h=1}^W\min(n,j_h)^2 .
$$

### Recover the full sumset count

For $1\le i\le n$, summing $i$ elements from $[L,D]$ gives the whole
integer interval $[iL,iD]$. This follows by distributing any offset
in $[0,i(D-L)]$ over $i$ choices in $[0,D-L]$. With $n-i$ additional
zeros these intervals all belong to $nA$. Since $D=2L+d-2\ge2L$,
we have $iD+1\ge(i+1)L$ for $i\ge1$. Their union is $[L,nD]$.
Every sum of $n$ elements of $A$ is at most $nD$, and a sum below $L$
uses only elements of $F$. Therefore

$$
nA=(nF\cap[0,L-1])\ \cup\ [L,nD]
$$

with disjoint union. Reflecting each of the $n$ terms gives
$nG=nf-nA$, so reflection preserves its cardinality. Thus

$$
|nG|=nD-L+1+H(n),\qquad
\beta_G(n)=H(n)-(k-1)-C(n-1),
$$

where the second identity uses $|G|=m-1+k$ and
$2(|G|-1)-D=d+2(k-1)=C$.

### Prescribe the signs and settle the tail

At $n=1$, $H(1)=k$ and $\beta_G(1)=1=p(1)$. For $2\le n\le N$
the low square increases by $2n+1$ because $n\le R$. A square for a
high point increases by $2n-1$ exactly when $j_h\ge n$, and stays
constant otherwise. There are $W_n$ such high points. Hence

$$
\beta_G(n)-\beta_G(n-1)=2n+1+(2n-1)W_n-C=\delta_n.
$$

Induction gives $\beta_G(n)=p(n)$ for $1\le n\le N$. In particular,
the signs are positive at $n\in T$ and strictly negative at the
remaining indices in $[2,N]$.

For $n>N$ all high squares are constant across that step. The low
square increases by at most $2R+1=4N-1$. Since
$C=2+2NM>4N-1$, the integer excess decreases by at least one on
every step after $N$. With $\beta_G(N)\le1$, this gives
$\beta_G(n)\le0$ for every $n>N$. This proves $\mathcal B(G)=T$
for all eligible targets. In the empty case, $N=2$ and $p(2)=1-M<0$.
For fixed $T$, $d$ is fixed and $f=2(R+1)a+d-1$ increases with $a$.
The resulting gapsets have distinct Frobenius numbers, giving
infinitely many realizations of each $T$.

## Falsifier

A finite target unattainable by any gapset would refute the stronger
form of Question 4.3. The construction makes a sharper claim that can
be tested by computing exact iterated sums for any admissible
parameters and comparing them with the formula for $|nG|$.

Taking $T=\{2,4\}$ gives $\beta_G(2)=\beta_G(4)=1$ and
$\beta_G(3)=1-M=-104$. Thus $\mathcal B(G)$ fails the interval
property in Question 4.1. This strict valley also refutes weak
unimodality in Question 4.2. A mode at or after $3$ would force
$\beta_G(2)\le\beta_G(3)$, and a mode at or before $3$ would force
$\beta_G(3)\ge\beta_G(4)$. The refutations apply to gapsets and
therefore to general finite integer sets. Both use indices at least
two. Targets with arbitrarily many separated points also give
arbitrarily many connected components in the integer support.
The original paper already answers Question 4.2 negatively via
Proposition 3.7. Its $k=1$ gapset has
$(\beta_G(2),\beta_G(3),\beta_G(9))=(-2,-4,2)$ and positive support
$[9,11]$. The earlier public gapsets with support $\{2,6\}$ and
$\{2,4\}$ answer Question 4.1 negatively and realize those two
particular targets for Question 4.3.
[Proposition 3.7 formulas](https://arxiv.org/pdf/2011.09187v2#page=11) ·
[$\{2,6\}$ witness](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297256522) ·
[$\{2,4\}$ witness](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297374786)

## Evidence

Direct iteration from $0G=\{0\}$ by $(n+1)G=\bigcup_{g\in G}(g+nG)$
agrees with the full count formula through $n=R+2$ for all eight
targets $T\subseteq\{2,3,4\}$ at $a=(W+1)b$, using the caps in
nondecreasing order. The same comparison holds at $a=2(W+1)b$ for
$T=\varnothing$ and $T=\{2,4\}$. At the smaller $a$, the empty target
has genus $93$, Frobenius number $171$ and excess values
$(1,-2,-9,-23,-37)$ from $n=1$. For $T=\{2,4\}$ the genus is
$34160$, the Frobenius number is $67477$, and the first four excess
values are $(1,1,-104,1)$.

A separate concrete gapset
$G_*=[1,53]\cup\{61,63,99,100,106,107\}$ supplies a smaller finite
check. Its complementary semigroup has multiplicity $54$, since
its positive members are at least $54$ and any sum of two exceeds
$107$. Starting with the mask $1$ for $0G_*=\{0\}$, at each step
take the bitwise union of the current mask shifted left by each
allowed summand. By induction the set bits represent the exact sums.
Counting them gives $(59,175,289,405,523,637,743)$ for $n=1,\ldots,7$.
For $n\ge6$, the range $[n,107n]$ gives
$|nG_*|\le106n+1$ and $\beta_{G_*}(n)\le59-10n\le-1$. Thus this
example has support $\{2,5\}$.

The formal companion on draft #37052 at
`58caecdf6149249c01ff57023e82464ba24b33b8` uses the same construction
scheme with $M=(2N)!$, which can change the resulting gapset. Its
private theorem proves the factorial witness's exact cardinality and
signed excess at every $n\ge1$, its nonpositive tail for $n>N$, and
its exact support. The public theorem gives an actual additive
complement, its least positive member and least conductor, depth two,
a conductor above any prescribed bound, and support $T$.
[Draft #37052](https://github.com/the-omega-institute/trureturing/pull/37052) ·
[Private theorem](https://github.com/the-omega-institute/trureturing/blob/58caecdf6149249c01ff57023e82464ba24b33b8/D5/S3/Arith/NumericalSemigroups/Buchweitz/Realization.lean#L27) ·
[Public theorem](https://github.com/the-omega-institute/trureturing/blob/58caecdf6149249c01ff57023e82464ba24b33b8/D5/S3/Arith/NumericalSemigroups/Buchweitz/Realization.lean#L129)

The four candidate freeze records on that draft are output from the
local writer. First-freeze admission for the four formal modules
requires qualifying evidence that predates the probes. The draft's
review found that evidence insufficient for both the open-problem
resolution and escape-witness admission routes. Issue #37034 records
that the mathematical arguments preceded the issue. The lcm proof
above supplies the written result independently.
[Candidate freeze records](https://github.com/the-omega-institute/trureturing/tree/58caecdf6149249c01ff57023e82464ba24b33b8/Golden/Frozen/state/D5/S3/Arith/NumericalSemigroups/Buchweitz) ·
[Research issue](https://github.com/the-omega-institute/trureturing/issues/37034)

## Triage

The construction addresses the original quantifiers on actual gapsets.
The exact count uses all sum orders, and the multiplicity and
Frobenius bounds certify depth two. The same proof answers the finite
set form of Question 4.3.

## ASSUMED-UNVERIFIED

Optimality of the genus or Frobenius number and literature priority
remain unverified. The literature note records the search scope and the
related sumset-order results.
[Literature note](../Library/Semigroups/eliahou2023buchweitz.md)
