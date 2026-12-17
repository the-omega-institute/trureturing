---
slug: gaiser-zavhorodko-2026-problem-5-2
bibkey: gaiserzavhorodko2026unitfractions
doi: 10.48550/arXiv.2612.02949
url: https://arxiv.org/abs/2612.02949v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoThree.exactEndpointThree
---

# Gaiser–Zavhorodko Open Problem 5.2

## Problem

For every pair of integers $k>\ell\ge3$, is the off-diagonal Rado number $f(\mathcal L_k,\mathcal U_\ell)$ equal to $k\ell(\ell-h+1)$ for some integer $1\le h\le\ell$? This Rado number is the least positive $N$ such that every red–blue colouring of $[1,N]$ contains a red solution to $\sum_{i=1}^{k}x_i=y$ or a blue solution to $\sum_{i=1}^{\ell}1/u_i=1/v$. Each input and the output lie in $[1,N]$ and have the indicated colour. Inputs may repeat. [Definitions](https://arxiv.org/html/2612.02949v1#S1) · [Open Problem 5.2](https://arxiv.org/html/2612.02949v1#S5.Thmtheorem2)

## Motivation

Table 1 gives the consecutive cases $(k,\ell)=(4,3)$ and $(5,4)$ with values 36 and 80. Theorem 3.3 gives $k\ell^2$ for each fixed $\ell\ge2$ and sufficiently large $k$. The repository establishes $9k$ throughout the $\ell=3$ family with $k\ge4$. [Table 1](https://arxiv.org/html/2612.02949v1#S2.T1) · [Theorem 3.3](https://arxiv.org/html/2612.02949v1#S3.Thmtheorem3)

## Gap

The table and eventual formula leave two uniform ranges to address. At reciprocal arity four, the goal is $16k$ for every $k\ge5$. At consecutive arities $k=\ell+1$ with $\ell\ge5$, the goal is $3\ell(\ell+1)$. The latter range excludes $(5,4)$, whose value 80 exceeds $3\cdot5\cdot4$. [Issue #42337](https://github.com/the-omega-institute/trureturing/issues/42337)

## Route

### Four reciprocal inputs

For any $N<16k$, colour $[4,4k-1]\cap[1,N]$ red. A red sum is at least $4k$. If a blue output $v$ is at least $4k$, the four input reciprocals sum to more than $1/(4k)\ge1/v$. For $v\le3$, four small inputs give at least $4/3$ and four large inputs give at most $1/k$. With mixed inputs, scaling by 6 gives integral contributions at denominators 1, 2 and 3. The large contributions have a positive sum at most $18/(4k)<1$, so they cannot equal the difference of the integers.

At $N=16k$, an avoiding colouring forces $kx$ blue from red $x$ and $4x$ red from blue $x$ when the multiples lie in range. Splitting by the colour of 1 gives $a\in\{1,4\}$ with $a,16a,4ka$ red and $4a$ blue. Write $k=5q+r$ with $0\le r<5$. If $r\le2q$ and $2a$ is red, take $q$ copies of $16a$ and $3r$ copies of $2a$, padding with $a$ to length $k$. If $2a$ is blue, scaling forces $8a$ red and $1/(4a)+3/(12a)=1/(2a)$ forces $12a$ red. Set $m=q+r$ and $2q-r=2p+e$ with $e\in\{0,1\}$. Use $p$ copies of $16a$, $e$ copies of $12a$, $m-p-e$ copies of $8a$, and $k-m$ copies of $a$. Both constructions sum to $4ka$.

The inequality $r\le2q$ fails only at $k=8,9$. At $k=8$, a red $2a$ gives eight copies summing to $16a$. A blue $2a$ contradicts blue $k$ when $a=1$ and red $k$ when $a=4$. At $k=9$, use seven copies of red $2a$ and two copies of $a$, or one copy of the forced red $8a$ and eight copies of $a$. Both sums are $16a$.

### Consecutive arities

Let $k=\ell+1$. For $N<3k\ell$, colour $[3,3k-1]\cap[1,N]$ red. A sum
of $k$ red entries is at least $3k$. Every input denominator in a blue
reciprocal solution exceeds the output denominator, by positivity of the
other terms. A blue output of 1 permits at most one input of 2 and the
remaining inputs contribute at most $\ell/(3k)<1/2$. For output 2 the same
bound applies to the entire sum. For a blue output at least $3k$, the
input reciprocals sum to at least $\ell/N>1/(3k)$.

At $N=3k\ell$, suppose both equations are avoided. Red $x$ forces blue
$kx$ and blue $x$ forces red $\ell x$ whenever the multiples fit. A red
$a\in\{1,2,3\}$ would force $ka$ blue, $k\ell a$ red, $\ell a$ blue and
$\ell^2a$ red. The red sum of $\ell$ copies of $a$ and one copy of
$\ell^2a$ then equals the red output $k\ell a$. Thus 1, 2 and 3 are blue
and $\ell$ is red. The least red integer $m$ satisfies $4\le m\le\ell$.

If $a<b$ are blue and $1/a-1/b=1/d$, then $d(\ell-1)$ is red whenever it
fits. A blue copy of $b$ and $\ell-1$ blue copies of $d(\ell-1)$ would
otherwise give a blue reciprocal solution with output $a$. For $m=4$,
the pair $(2,3)$ forces $6(\ell-1)$ red, which in turn forces 6 blue
via $6\cdot4+(\ell-5)\cdot6=6(\ell-1)$. The blue numbers 1 and 6 then
force $2(\ell-3)$ red by $3/6+(\ell-3)/(2(\ell-3))=1$. The red sum
$\ell\cdot4+2(\ell-3)$ reaches the red output $6(\ell-1)$. For $m=5$,
the red entries $2(\ell-1),2\ell,3\ell$ and $\ell-2$ copies of 5 sum
to the red output $12(\ell-1)$.

For even $m\ge6$, use $(a,a+1)$ with $a$ minimal such that
$D=a(a+1)\ge m+4$. For odd $m\ge17$, use $(2r,2r+4)$ with $r$ odd and
minimal such that $D=r(r+2)\ge m+4$. In each case both pair entries
are below $m$. The previous product is at most $m+2$ and the product
increment gives $2\le D-m-2<m$. Since $D$ and $m$ have the same parity,
$u=2$ and $v=D-m-2$ are even and realized by the pairs $(u/2,u)$
and $(v/2,v)$. For $m=7,9,11,13,15$ use explicit pairs. In all cases
$D=m+u+v\le3m$. The red sum of $u(\ell-1)$, $v(\ell-1)$ and $\ell-1$
copies of $m$ equals the red output $D(\ell-1)$.

## Falsifier

For any allowed parameter in either family, an avoiding colouring at the claimed endpoint or a forcing endpoint strictly below it would falsify that formula.

## Evidence

`D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFour.exactEndpointFour` states that $16k$ forces and every smaller natural endpoint fails to force. Its forcing predicate uses the repository's `HasRed` predicate and the four-input instance of the reciprocal-list condition. The conjunction identifies the least endpoint and therefore the off-diagonal Rado number.

The Lean declaration
`D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoConsecutive.exactEndpointConsecutive`
states forcing at $3\ell(\ell+1)$ and failure of forcing at every smaller
natural endpoint. Lists encode the exact input counts and permit repeated
entries. `InColour` checks positivity, the endpoint, and the colour of
each entry. A Boolean colouring of the naturals can represent any colouring
of $[1,N]$ by extending it arbitrarily outside that interval.

## ASSUMED-UNVERIFIED

The two arguments use the stated arity ranges. The general formula for $k>\ell\ge3$ remains open beyond the established cases.

## Triage

The arity-four result yields $h=1$. The consecutive-arities result yields $h=\ell-2$ for $\ell\ge5$. Both give exact thresholds in their respective ranges.
