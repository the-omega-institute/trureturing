---
slug: aliabadi-2026-slow-recurrence-question-6-2
bibkey: aliabadi2026slowrecurrences
doi: 10.48550/arXiv.2611.05424
url: https://arxiv.org/pdf/2611.05424v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/SlowRecurrence/CriticalSet.criticalSet_counts
---

# Aliabadi’s asymptotic constants for slow recurrences

## Problem

Question 6.2 in arXiv:2611.05424v1, page 12, asks the following.

> For fixed $m\ge3$, does there exist a constant $C_m>0$ such that
> $|I_{T_m}(Q_m)\cap [1,x]|=C_m\log x+o(\log x)$?
> If so, determine $C_m$ and describe the contribution from non-distinguished initial pairs.

For $P_m=(m-1,m)$ and $Q_m=(m^2-1,m^2)$, $I_{T_m}(Q_m)$ includes every
positive integer for which the maximum attainable index of a positive
integer $Q_m$ walk is at least that of a positive integer $P_m$ walk.
[Versioned source, page 12](https://arxiv.org/pdf/2611.05424v1#page=12)

## Motivation

Aliabadi bounds the full count by $O_m(\log x)$ and computes the leading
term for the distinguished values from $(1,1)$. The leading coefficient
of the entire tie-permitted critical set also depends on the other
initial pairs.

## Gap

Spiro's *Slow recurrences* gives the general upper-bound context.
Aliabadi's Theorem 1.2 bounds the seed sum at each index. Corollary 5.2
counts the distinguished values only. The preregistration records the
full coefficient, the proposed residue criterion, and the bounded
literature search. The current published catalogue has no matching entry.
[Preregistration #39326](https://github.com/the-omega-institute/trureturing/issues/39326) ·
[Spiro](https://doi.org/10.1016/j.jnt.2020.05.011) ·
[Published catalogue](https://the-omega-institute.github.io/trureturing-mdbook/open-problems.html)

## Route

Write $D=m^2+1$, $M=mD$ and
$(K_0,K_1,K_2,K_3)=((m+1)(1-m^2),1-m^2,D,(m+1)^2)$.
At every index $t+1$ with $t\ge8$, the critical values are exactly
those encoded by the positive seeds $(a,b)$ with $c=a+b\le D$ and
$m(K_{t\bmod4}c\bmod M)\ge c(m+1)^2$, using the least nonnegative
residue. The bound on $c$ follows from testing attainment by $P_m$
at index $t+2$. The sign of its candidate coefficient gives the
criterion, including zero residues and equality in the comparison.
The bounded seeds attain their exact $Q_m$ maximum at $t+1$.
The value map is injective on bounded seeds within and across these
indices.

Above the product of the two positive consecutive $Q_m$ coefficients
at index 9, a positive representation exists at that index. Thus
only finitely many critical values precede the stable enumeration.
For a fixed winning residue $r$ and sum $c$, each of the $c-1$ ordered
positive pairs gives values $N_t=A m^{2t}+\delta$ at indices $t+1$ with
$t\equiv r\pmod 4$, where $A>0$ and $\delta$ is constant on this class.
Thus $N_{t+4}-\delta=m^8(N_t-\delta)$.
Each contributes $\log x/(8\log m)+O_m(1)$ distinct values to the count.

## Falsifier

An eligible seed giving a different sign criterion at $t\ge8$, a
collision among stable seeds, or an uncovered critical value above the
cutoff would invalidate the proposed counting argument. The exact source
comparison allows ties and takes the maximum over all positive walks.

## Evidence

The Lean theorem criticalSet_counts proves the existence of the positive
coefficient with the paper's $o(\log x)$ remainder. It gives the bounded
error $O_m(1)$ for the full count, the count of critical distinguished
values, and the count of critical values outside the distinguished
sequence. The cutoff variable is real and tends to positive infinity.

## Triage

### What the settlement shows

This is a first-tier author-stated question and a rank-one candidate
under the selection policy because it has a proof for every integer
$m\ge3$. The proof uses a uniform residue criterion and an injective
logarithmic count. Define
$W_r(m)=\sum_{c=2}^{D}(c-1)\mathbf 1\{m(K_rc\bmod M)\ge c(m+1)^2\}$.
The full coefficient is $\sum_r W_r(m)/(8\log m)$. The distinguished
coefficient is $3/(8\log 3)$ when $m=3$, and $4/(8\log m)$ for $m\ge4$.
Subtracting it from the full coefficient gives the contribution of
the other initial pairs.

## ASSUMED-UNVERIFIED

The bounded literature and catalogue screen cannot establish completeness
of public or unpublished prior art. Four-slot registrations require the
exact source bindings and intervention proofs tracked in the public audit
issue. [Reg audit #39357](https://github.com/the-omega-institute/trureturing/issues/39357)
