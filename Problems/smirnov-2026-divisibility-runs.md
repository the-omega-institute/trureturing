---
slug: smirnov-2026-divisibility-runs
bibkey: smirnov2026divisibility
doi: 10.5281/zenodo.23217284
url: https://doi.org/10.5281/zenodo.23217284
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/SmirnovDivisibilityRuns.result
---

# Smirnov’s unbounded divisibility runs

## Problem

Nicholas Smirnov, *Finite Divisibility Runs Between Generalized Fibonacci and Tribonacci Sequences*, *Integers* 26 (2026), A122, §7, printed p. 11, asks,
“A remaining question is whether $E(B)\to\infty$.”

The integer sequences have seeds $P_1=x$, $P_2=y$, $Q_1=a$, $Q_2=b$, $Q_3=c$.
With $n\ge 1$, the recurrences are $P_{n+2}=P_{n+1}+P_n$ and
$Q_{n+3}=Q_{n+2}+Q_{n+1}+Q_n$. Equation (1) defines the run length
$L(x,y;a,b,c)$ as the supremum over nonnegative integers $\ell$ such that
$P_n\ne 0$ and $P_n\mid Q_n$ for every $1\le n\le\ell$. Length zero is
allowed. A zero denominator ends the run, and $L=\infty$ if all indices pass.
Equation (2) defines $E(B)$ for $B\ge1$ as the maximum of those lengths over
all integer seeds in $[-B,B]^5$ with $(x,y)\ne(0,0)$ and
$(a,b,c)\ne(0,0,0)$.
[Versioned source and verified locator](../Library/RecurrenceAlgebraic/smirnov2026divisibility.md)

## Motivation

Smirnov’s Theorem 1 establishes that every admissible run is finite, and the
paper’s Theorem 2 bounds the seed-box maximum above by a constant times
$\log B$ for $B\ge 2$. The
question asks whether these finite lengths grow unboundedly with the seed box.

## Gap

Tier 1. The bounded independent search found no resolution of the exact §7
question in its checked sources. Fixed-prime divisibility in generalized
Fibonacci sequences, strong divisibility for Fibonacci polynomials, and
Fibonacci–Tribonacci convolution identities address different relations.
The checked Atlas-Lean revision includes same-paper results, including
Theorem 1, and its wanted file lists separate quantitative results.
[Public preregistration and literature scope](https://github.com/the-omega-institute/trureturing/issues/35894)

## Route

Set $M_r=\prod_{n=1}^{r}F_n$ with $M_0=1$, and use
$(x,y;a,b,c)=(1,1;M_r,M_r,M_r)$. Recurrence uniqueness gives $P_n=F_n>0$
and $Q_n=M_rT_n$, where $T$ has initial terms $(1,1,1)$ and the Tribonacci
recurrence. Each $F_n$ through $r$ divides $M_r$. Both seed tuples are nonzero,
and the same quintuple belongs to every box with $B\ge M_r$.

All terms of $T$ are odd because the sum of three odd integers is odd. At
$n=3\cdot2^{M_r+1}$, Lang’s dyadic result gives $2^{M_r+3}\mid F_n$.
If $F_n\mid M_rT_n$, coprimality would imply $2^{M_r+3}\mid M_r$, which
contradicts $0<M_r<2^{M_r+3}$. The resulting length is finite and at least
$r$. The argument applies also to real $B\ge1$ because the integer seed box
for $B$ equals the box for $\lfloor B\rfloor$.

## Falsifier

An allowed threshold target $r$ for which $E(B)<r$ at arbitrarily large seed
radii would contradict the eventual statement. For the displayed
construction, failure at a prefix index $1\le n\le r$ or divisibility at
the stated dyadic index would invalidate the certificate.

## Evidence

The Lean module represents the paper’s index $n$ by the zero-based index
$i=n-1$. The function `E` takes a finite maximum of extended-natural run
lengths over the displayed seed set. The natural radius $B=0$ uses the
empty-box value zero. The theorem `result` states
$\forall r\in\mathbb N\,\exists B_0\in\mathbb N$, with $B_0\ge1$, such
that $r\le E(B)$ for every natural $B\ge B_0$. It proves finiteness for
its exhibited seed via the dyadic obstruction. The attribution of finiteness
for arbitrary admissible seeds is to the source’s Theorem 1.
The scoped Mathlib report gives `result` the declaration ID
`sha256:82600b9e3c8c02ee227c911894afdc5bd1df1faf8193744b4d6746fff5f3fae2`
and measures `Classical.choice`, `Quot.sound`, and `propext`. The Reg
source-equivalence binding selects the readout $B \mapsto E(B)$ in the exact
theorem. The certificate uses the constant-zero readout to show sensitivity
and uses $E(0)=0$ and $E(B)\ge 1$ at the threshold for $r=1$ to show observational
dependence. Its continuation is open.
[Blueprint](../Blueprint/D5/S1/Recurrence/SmirnovDivisibilityRuns.md) · [Reg evidence source](../Reg/D5/S1/Recurrence/SmirnovDivisibilityRuns.lean)

## Triage

### What the settlement shows

- **Kernel-checked.** The proof of `result` uses the Fibonacci prefix product
  as its threshold, and `witness_runLength` checks the finite witness.
  The box permits a common factor in the numerator triple. The denominator
  pair and the whole quintuple have gcd one because the first two entries
  are both one.
- **Kernel-checked.** `witness_failure` shows that divisibility fails at the
  specified dyadic index. `denominator_witness` identifies every denominator
  with a positive-index Fibonacci number, so this obstruction occurs even
  with positive denominators throughout.
- **Open here.** The threshold is a sufficient bound. Its sharpness, a
  matching logarithmic lower bound or asymptotic for $E(B)$, and further
  asymptotics for $A_B(r)$ are outside the settlement. The article’s finite-run
  theorem, upper bound, and counting results do not require the §7 answer.

## ASSUMED-UNVERIFIED

Priority beyond the sources checked in the preregistration is unverified.
