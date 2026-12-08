---
slug: gibbs-miceli-2024-amended-rascal-recurrence
bibkey: gibbsmiceli2024rascal
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.pdf
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.result
---

# Gibbs–Miceli's amended Rascal recurrence

## Problem

Amelia Gibbs and Brian K. Miceli, *Two Combinatorial Interpretations of
Rascal Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.2,
§5, p. 20, Conjecture 25, ask for a correction
$E:\mathbb Z^3\to\mathbb N$ in the quotient
$$
R^{(j)}_{n,k} =
\frac{R^{(j)}_{n-1,k}R^{(j)}_{n-1,k-1}+E(n,k,j)}{R^{(j)}_{n-2,k-1}}
$$
on the printed domain $n\ge2$, $0\le k\le n$, $j\ge1$.
[Journal, §5, p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.pdf#page=20)

## Motivation

The recurrence asks how three earlier entries at a fixed cutoff determine
a generalized Rascal number. The correction also answers the authors'
question about a closed form. [Preregistration #39439](https://github.com/the-omega-institute/trureturing/issues/39439)

## Gap

For every $n\ge2$, $j\ge1$ and $k\in\{0,n\}$ in the printed domain, the
denominator is zero under the paper's zero extension. The two arguments
are $(n-2,-1)$ and $(n-2,n-1)$, respectively. One parent factor is also
zero at each edge. The printed quotient is therefore undefined there for
every choice of $E$, including at $(n,k,j)=(2,0,1)$, where the left side
is $1$. The amended statement uses the product equation on the entire
triangle and the rational quotient on the interior. The same amendments
include cutoff zero. [Journal, §5, p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.pdf#page=20)

## Route

For $0\le k\le n$ and $j\ge0$, use
$R^{(j)}_{n,k}=\sum_{r=0}^j\binom{k}{r}\binom{n-k}{r}$, with zero outside
that domain. The run-length argument in Theorem 19 gives the lower
index $r$ in both coefficients. For $1\le k<n$ put $a=k$ and $b=n-k$.
Pair the two off-diagonal terms in the difference of the Rascal products.
The correction is the sum over $0\le r<s\le j$ of the products
$M_a(r,s)M_b(r,s)$, with
$$
M_t(r,s)=\binom{t-1}{r}\binom{t}{s}-\binom{t-1}{s}\binom{t}{r}.
$$
For $t>0$, $tM_t(r,s)=(s-r)\binom{t}{r}\binom{t}{s}$, including when
$s>t$. Both minors are nonnegative, and the pair $(0,1)$ contributes
one when $j\ge1$. Extend $E$ by zero outside the interior with
nonnegative cutoff. The zero-index denominator term is one throughout
that interior. [Journal, §5, p. 16](https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.pdf#page=16)

## Falsifier

An admissible entry violating the product equation, an interior zero
denominator or a mismatch in the weighted correction would falsify the
amendment. The least row with an interior is $n=2$, where $k=1$ and
the denominator is $R^{(j)}_{0,0}=1$. At $j=0$ the weighted sum is empty.

## Evidence

The theorem
`D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.result`
proves the five clauses of the amended statement.

1. For $n\ge2$, $0\le k\le n$, $j\ge0$,
   $R^{(j)}_{n,k}R^{(j)}_{n-2,k-1}=R^{(j)}_{n-1,k}R^{(j)}_{n-1,k-1}+E(n,k,j)$.
2. For $n\ge2$ and $j\ge0$ the two endpoint denominators and both endpoint
   corrections vanish.
3. For $1\le k<n$ and $j\ge0$ the denominator is positive, the quotient
   holds over $\mathbb Q$, and $k(n-k)E(n,k,j)$ equals
   $$
   \sum_{0\le r<s\le j}(s-r)^2
     \binom{k}{r}\binom{k}{s}\binom{n-k}{r}\binom{n-k}{s}.
   $$
4. For $1\le k<n$ and $j\ge1$, $E(n,k,j)>0$.
5. For all signed $n,k$, $E(n,k,0)=0$.

The theorem uses `Classical.choice`, `propext` and `Quot.sound`. The four-slot Reg
audit remains open. The compiled realization has neither an accepted
source selection nor a binding certificate. [Reg #39460](https://github.com/the-omega-institute/trureturing/issues/39460)

## Triage

Tier 1. The typed Proved result covers the amended identity. The
preregistered adjacent-minor derivation gives the weighted correction
uniformly over the three input parameters. On the interior the product
equation determines $E$ uniquely, and the edge equations force $E=0$
there. At cutoff zero every in-triangle entry is one. Conjecture 25
concerns adjacent entries. Corollary 21 separately gives the row sums.
[Preregistration #39439](https://github.com/the-omega-institute/trureturing/issues/39439)

## ASSUMED-UNVERIFIED

The bibliography search in #39439 found no earlier proof of the exact
correction in the checked sources. Worldwide priority remains unverified.
[Preregistration #39439](https://github.com/the-omega-institute/trureturing/issues/39439)
