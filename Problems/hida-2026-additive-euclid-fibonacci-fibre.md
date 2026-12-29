---
slug: hida-2026-additive-euclid-fibonacci-fibre
bibkey: hida2026additive
doi: 10.5281/zenodo.24474166
url: https://math.colgate.edu/~integers/aag5/aag5.pdf
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.Realizes
---

# The Fibonacci fibre of Hida's infinite additive Euclid coding

## Problem

Takanori Hida, *An Additive Variant of the Game Euclid*, *Integers* **26**
(2026), G5, §4, p. 19 asks:

> For which $(x_1,x_2)\in X_R\setminus E$, is the associated infinite sequence identical to the Fibonacci sequence (or some other known integer sequences)?

This dossier treats the specified code $1,1,2,3,5,8,\ldots$. Here
$X_R=\{(x,y):0\le y\le x<1\}$ and $E$ consists of positions from which
every legal play terminates. The journal and Zenodo PDFs agree byte for
byte, with SHA-256 `c2c31ad9e4ab8ff643cfd529bbc4fcb6f7cc66b142cdcb3393513f787a60a5cb`.
[Journal PDF](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=19) · [Zenodo edition](https://doi.org/10.5281/zenodo.24474166) · [Library note](../Library/Analysis/hida2026additive.md)

## Motivation

A fibre is the set of starts that give one prescribed infinite code.
For the positive Fibonacci code, the full fibre is a nondegenerate
half-open segment. Its end on the diagonal belongs to the fibre, and
its end on the boundary $x=1$ is excluded by the starting domain.

## Gap

Theorem 3 supplies the forward coding and shows that its infinite digits
are positive and weakly increasing. The Fibonacci question asks for the
inverse image of a particular code, including all realizing starts.
The earlier injectivity dossier exhibits two starts for the separate code
$4,16,64,\ldots$. [Theorem 3 and proof](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=14) · [Injectivity dossier](hida-2026-additive-euclid-injectivity.md) · [Issue #47918](https://github.com/the-omega-institute/trureturing/issues/47918)

## Route

With zero-based indexing use $a_i=F_{i+1}$, where $F_0=0$ and $F_1=1$.
For a nonterminal pair $(x_i,x_{i+1})$, the move rule groups every legal
play to $(x_{i+1},x_{i+2})$ within $a_i$ moves. The total multiplier is
$a_i=\lceil(1-x_i)/x_{i+1}\rceil$ and the wrap gives
$x_{i+2}=x_i+a_ix_{i+1}-1$. A zero second coordinate terminates play.
Thus the grouped-step argument from Theorem 3's proof identifies starts
in $X_R\setminus E$ with infinite positive grouped orbits. Lean's
`Realizes a x` encodes precisely the initial order $0<x_1\le x_0<1$,
the recurrence and ceiling, and $0<x_{i+2}<x_{i+1}$ at every step. Lean's
index zero is Hida's index one. [Real domain and grouped step](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=13) · [Definition of `Realizes`](../D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.lean#L18)

Write $t=x_5$ and $u=x_6$. Inverting the digits $1,1,2,3,5$ gives
$$
(x_0,x_1,x_2,x_3,x_4)=(14-90t+17u,\,-7+53t-10u,\,6-37t+7u,\,-2+16t-3u,\,1-5t+u).
$$
In a realizing orbit, $u<t$ and $x_1\le x_0$ give $116t<21$, so
its decreasing tail lies in the box $[0,1/5]^{\mathbb N}$. For every
$t\in[0,1/5]$, let $z(t)$ be the unique sequence in the box satisfying
$$
z_0(t)=t,\qquad z_{j+1}(t)=\frac{1-z_j(t)+z_{j+2}(t)}{F_{j+6}}
\quad(j\ge0),\qquad u(t)=z_1(t).
$$
The update has contraction constant at most $1/4$ in the uniform metric.
Uniqueness makes $u(t)=c+mt$ affine, with $|m|\le1$ from the uniform
distance bound between fixed points. The fixed-point equation puts
$F_{j+6}z_{j+1}(t)$ in $[4/5,6/5]$. Since
$F_{j+7}>3F_{j+6}/2$, the tail is positive and strictly decreasing from
$z_1$. In particular, $0<u(t)\le3/20$.

With this bound, the full initial order through $u<t$ is equivalent to
$13<90t-17u(t)$ and $143t-27u(t)\le21$. The recurrence and strict
remainder bounds give $a_i-1<(1-x_i)/x_{i+1}<a_i$, so the ceilings agree.
At $t=1/6$ the tail equation gives $349/3120\le u(t)\le361/3120$.
Together with $0<u(t)\le3/20$ at $t=0$ and $t=1/5$, these bounds bracket
the unique level roots of the two strictly increasing affine expressions.
$$
90\alpha-17z_1(\alpha)=13,\qquad
143\beta-27z_1(\beta)=21,\qquad
0<\alpha<1/6<\beta<1/5.
$$
Equivalently, $\alpha=(13+17c)/(90-17m)$ and
$\beta=(21+27c)/(143-27m)$. Hence the exact parameter range is
$(\alpha,\beta]$. The start is the affine function
$P(t)=(14-90t+17u(t),\,-7+53t-10u(t))$. Its first coordinate strictly
decreases, so the fibre is exactly
$$
\{(1-r)P(\alpha)+rP(\beta):0<r\le1\}.
$$
The excluded endpoint is $P(\alpha)=(1,(11+\alpha)/17)$ and the included
start is $P(\beta)=((21+\beta)/27,(21+\beta)/27)$.

## Falsifier

A realizing start outside this segment or a point of the segment whose
orbit leaves the ordered domain, reaches zero, or misses a Fibonacci
ceiling would falsify the classification. The two level equations test
the open boundary at $x_0=1$ and the included diagonal at $x_0=x_1$.

## Evidence

Lean 4.35.0 checked `D5.S0.Certificates.Games.HidaFibonacciFibre.result`.
Its declaration statement ID is
`sha256:a37ef25dff145bec1eb7a189839d23b5196f8fa0924cfbc66368d6c4e1d27e5c`.
The frozen module statement ID is
`sha256:32dc7dd843101a54c9f465bc4a96731c8afbbb57e7153570e0bb88a13ae4a188`.
The theorem's axiom closure is `Classical.choice`, `Quot.sound`, and
`propext`. It uses `Realizes (fun i => Nat.fib (i + 1))`, with the game
interpretation supplied by the grouped-step argument above.
[Lean result](../D5/S0/Certificates/Games/HidaFibonacciFibre.lean#L532) · [Public proof on #47918](https://github.com/the-omega-institute/trureturing/issues/47918#issuecomment-8166487131)

The combined scoped D5/Reg report has SHA-256
`63ef197a15dca8cc55c8f5e7a4399e8b28130fa091bdcb116ad5cef9ac2d0a9c`.
It records `declared_validated` for the source-equivalence registration.
The registration selects the first coordinate of the excluded endpoint.
Its continuation is recorded as open.
[Registration source](../Reg/D5/S0/Certificates/Games/HidaFibonacciFibre.lean)

## Triage

`theorem`. The endpoint classifies the entire fibre. The construction
uses the unique boxed tail, exact level roots and the two-way bridge
between admissible parameters and realizing orbits.

## ASSUMED-UNVERIFIED

Priority remains undetermined beyond the scoped literature search. The
Lean theorem classifies realizing grouped orbits. Its transfer to the
original game uses the grouped-play equivalence in Hida's proof of
Theorem 3. [Library search log](../Library/Analysis/hida2026additive.md#source-search-log) · [Issue #47918](https://github.com/the-omega-institute/trureturing/issues/47918#issuecomment-8166487131)
