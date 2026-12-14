---
slug: benfield-lippard-2025-pisano-question-4-32
bibkey: benfieldlippard2025pisanozeros
doi: null
url: https://arxiv.org/abs/2407.20048v2
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/LucasEvenDescent.entry_point_spec
  - D5/S1/Recurrence/LucasCompanion.companion_power_shape
---

# Benfield and Lippard's Question 4.32 on Pisano zero counts

## Problem

Brennan Benfield and Oliver Lippard, *Connecting Zeros in Pisano Periods to
Prime Factors of K-Fibonacci Numbers*, arXiv:2407.20048v2, printed p. 14,
Question 4.32 asks:

> For even $K$ and at least one of $m,n$ even, if $\omega_K(m)=1$ and
> $\omega_K(n)=2$ or $4$, when does $\omega_K(\operatorname{lcm}[m,n])=1$?

[Printed question](https://arxiv.org/pdf/2407.20048v2#page=14)

The sequence is $F_{K,0}=0$, $F_{K,1}=1$, and
$F_{K,j+2}=KF_{K,j+1}+F_{K,j}$. Section 4 defines the $K$-Pisano
period $\pi_K(d)$, order $\omega_K(d)$ and rank $\alpha_K(d)$ for positive
moduli $d$. The period is the first positive return of the residue pair
$(0,1)$. The rank is the first positive index with residue zero. The order
counts all zero residues in the half-open block $[0,\pi_K(d))$.
[Definitions and recurrence](https://arxiv.org/pdf/2407.20048v2#page=5) ·
[State-return interpretation](https://arxiv.org/pdf/2407.20048v2#page=6)

For every integer $K$ and positive natural moduli $m,n$ in the printed
range, write $a=\alpha_K(m)$, $b=\alpha_K(n)$, and $w=\omega_K(n)$.
The exact answer is

$$
\omega_K(\operatorname{lcm}(m,n))=1
\quad\Longleftrightarrow\quad v_2(b)+v_2(w)\le v_2(a).
$$

Here $v_2$ denotes the exponent of $2$ in a positive integer, and $w$ is
two or four. The comparison retains equality at the threshold.

## Motivation

The local zero counts say how each local rank sits inside its own period.
The question asks which additional information determines whether the
combined period and combined rank coincide. The two-adic size of the
rank at $m$ measures whether that rank supplies the extra factor $w$
in the period at $n$. Shared factors between $m$ and $n$ are allowed.

## Gap

Benfield and Lippard's Theorem 4.2 gives $\pi_K=\alpha_K\omega_K$, and
Theorems 4.3 and 4.19 give the two lcm identities. The paper attributes
these laws to Renault. Theorem 4.19 points specifically to Theorem 1 of
Renault's 2013 paper for the more general $(a,b)$ recurrence. Its specialization
uses recurrence coefficients $(K,1)$, so the coefficient controlling
invertibility is a unit at every positive modulus, including those with
shared factors. The source-specific step is the exact criterion after
substitution of the two orders in the printed question.
[Theorems 4.2–4.3](https://arxiv.org/pdf/2407.20048v2#page=5) ·
[Theorem 4.19](https://arxiv.org/pdf/2407.20048v2#page=7) ·
[Renault library note](../Library/notes/renault2013periodrankorder.md)

The bounded source check for [issue #44158](https://github.com/the-omega-institute/trureturing/issues/44158)
located the explicit question in arXiv v2 and inspected the cached citing
work *Fixed Points of K-Fibonacci Sequences*. That paper uses the period lcm
law. The check found no explicit settlement of Question 4.32 in that work.
[Citing work](https://arxiv.org/abs/2404.08194v2)

## Route

The rank lcm identity follows by testing divisibility of the same integer
term by each modulus. For the period lcm identity, work with the companion
matrix $\begin{pmatrix}K&1\\1&0\end{pmatrix}$, whose determinant is $-1$.
A power is the identity modulo the lcm exactly when it is the identity
modulo both moduli. The state $(F_{K,j},F_{K,j+1})$ returns to $(0,1)$ at
exactly those powers. At positive modulus the rank and period are positive.
The zero indices in the first period are multiples of the rank, and counting
them gives $\pi_K(d)/\alpha_K(d)$.

Since $\omega_K(m)=1$ and $\omega_K(n)=w$, the numerator and denominator
of the combined order are respectively $\operatorname{lcm}(a,wb)$ and
$\operatorname{lcm}(a,b)$. The denominator divides the numerator and is
positive. The quotient is one exactly when $wb\mid\operatorname{lcm}(a,b)$.
For every odd prime, $wb$ and $b$ have the same exponent. At two the
divisibility condition is $v_2(b)+v_2(w)\le\max(v_2(a),v_2(b))$.
Since $v_2(w)>0$, this is equivalent to the stated inequality.

## Falsifier

A triple $K,m,n$ satisfying the printed hypotheses for which exactly one
side of the biconditional holds would refute the criterion. In a direct
check, iterate the residue pair from $(0,1)$ to its first positive return
and count the initial zero exactly once. The same test applies to
overlapping moduli. At modulus one the state returns after one step and
the zero count is one.

## Evidence

The declaration GID is
`D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.question432_exact`.
[Lean owner](../D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.lean) ·
[Scribe source](../Blueprint/D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.scribe.cs)

The exact theorem is

```lean
theorem question432_exact (K : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (_hK : Even K) (_hmn : Even m ∨ Even n)
    (hmOrder : order K m = 1) (hnOrder : order K n = 2 ∨ order K n = 4) :
    order K (Nat.lcm m n) = 1 ↔
      padicValNat 2 (rank K n) + padicValNat 2 (order K n) ≤ padicValNat 2 (rank K m)
```

`rank_spec` and `kPeriod_first_return` give the least positive index and
least positive return at a positive modulus. `kStep_iterate_eq_kFib`
identifies the returned state with terms of the actual integer recurrence.
`order` is defined by counting zeros, and `order_eq_period_div_rank` proves
the quotient formula. `rank_lcm` and `kPeriod_lcm` are proved inside the
owner using the frozen Lucas entry-point and companion results. The endpoint
requires the two order premises and the printed parity premises. Each lcm
identity enters through its proved specialization.

## Triage

Tier 1, `theorem`. The admission basis is `open-problem-resolution` for
the named question in [issue #44158](https://github.com/the-omega-institute/trureturing/issues/44158).
The endpoint binds the proved quotient and dyadic criterion to the printed
range. That last application is bind-only. The module's live proof path
also establishes the recurrence, lcm and counting bridges. The utility is
`none` because the result is symbolic over arbitrary positive moduli and
uses neither numerical enumeration nor a finite certificate.

### What the settlement shows

**Proved.** In the printed range, the combined order is one exactly at
or above the stated rank-valuation threshold. The derivation uses positive
moduli and the supplied local orders. It therefore also yields the same
criterion with either parity premise dropped. The exact Lean endpoint
retains both parity premises.

## ASSUMED-UNVERIFIED

The literature check is bounded to the cited sources. Priority for the
explicit criterion, later settlements beyond that search, and agreement
with any journal version of the source remain unverified.
