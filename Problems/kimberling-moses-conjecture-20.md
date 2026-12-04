---
slug: kimberling-moses-conjecture-20
bibkey: kimberlingmoses2021advancedsubscripts
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/KimberlingMosesConjectureTwenty.result
---

# Kimberling–Moses Conjecture 20

## Problem

Clark Kimberling and Peter J. C. Moses, *Complementary Equations with Advanced
Subscripts*, Journal of Integer Sequences 24 (2021), Article 21.3.3, state
Conjecture 20 on printed page 17.

> The equation (17), where $b_0=1$, has a unique solution if and only if
> $$c\ge 2-u-v+k-vk.$$

Equation (17) is $a_n=u b_n+v b_{n+k}+c$ for every $n\ge0$. The
conjecture quantifies over integers $u,v,c$ and an integer index shift
$k\ge1$, with $1\le u\le v$. A solution is an ordered pair of strictly
increasing sequences of positive integers indexed from zero whose ranges
partition the positive integers, with $b_0=1$.
[Published PDF](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=17) · [Journal TeX](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.html) · [Source note](../Library/RecurrenceAlgebraic/kimberlingmoses2021advancedsubscripts.md)

## Motivation

The proposed bound would characterize unique solvability by a single offset
threshold for each $(u,v,k)$. Testing necessity requires a unique solution
below that threshold. [Preregistration #39430](https://github.com/the-omega-institute/trureturing/issues/39430)

## Gap

Section 6 invokes Theorem 1 to give uniqueness for $c\ge2-u-v$, which
includes $c=0$ at $u=v=k=1$. The paper also reports a below-range case at
$(u,v,k,c)=(1,2,1,-2)$, where Conjecture 20's threshold is itself $-2$.
For $u=v=k=1$, the conjectured threshold is $0$. Theorem 1's stated
application leaves the offset $-2$ outside its range.
[Published PDF, printed pp. 16–17](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=16)

## Route

At $u=v=k=1$ and $c=-2$, the index-zero recurrence gives
$a_0=b_1-1$. If $b_1=2$, then $a_0=b_0=1$, violating disjointness.
If $b_1\ge4$, both $a_0$ and $b_1$ exceed $2$, so neither range
contains $2$. Thus $(a_0,b_0,b_1)=(2,1,3)$.

For $n\ge1$, the recurrence gives $a_n-b_{n+1}=b_n-2\ge1$.
Complementarity and strict increase force $b_{n+1}$ to be the least
integer above $b_n$ outside $\{a_0,\ldots,a_{n-1}\}$. The recurrence
then forces $a_n$.

## Falsifier

At those parameters, $a_n=3n+2$, $b_{2j}=3j+1$, and $b_{2j+1}=3j+3$.
The ranges partition the positive integers by their residues modulo $3$.
The recurrence holds for both parities and $b_0=1$. The forced prefix and
induction establish uniqueness. Since $-2<0$, this unique solution
refutes the necessity direction of Conjecture 20. It also refutes the
following paragraph's identification of the printed threshold with the
least offset admitting a solution.

## Evidence

The closed definition `claim` encodes the full printed biconditional.
The frozen theorem `result : ¬ claim` uses the specialized existence and
uniqueness proof. Its axiom closure is `propext` and `Quot.sound`.
[Lean](../D5/S1/Recurrence/KimberlingMosesConjectureTwenty.lean) · [Blueprint](../Blueprint/D5/S1/Recurrence/KimberlingMosesConjectureTwenty.md) · [Frozen state](../Golden/Frozen/state/D5/S1/Recurrence/KimberlingMosesConjectureTwenty.lean.json)

## Triage

| Conclusion | Status |
| --- | --- |
| The conjectured bound is necessary for uniqueness | Refuted by `result` |
| The parameter choice $(1,1,1,-2)$ has a unique complementary solution | Proved in Lean |
| For $(u,v,k)=(1,1,1)$ there is no solution at $c=-1$ | Follows from $a_0=b_1$, which violates disjointness |
| Sufficiency of the printed bound throughout the full parameter range and a corrected general criterion | Open in this dossier |

Once the initial terms are forced, set $a'_n=a_{n+1}-2$ and
$b'_n=b_{n+1}-2$. Deleting the two initial terms removes exactly $1$ and
$2$ from the partition. Translation restores a partition of the positive
integers and gives $b'_0=1$ and $a'_n=b'_n+b'_{n+1}$. The inverse adds $2$
to both sequences and prepends $2$ to $a$ and $1$ to $b$. The initial
equation then holds because $b'_0=1$. This correspondence connects the
counterexample to the paper's $c=0$ uniqueness case. The Lean proof
establishes uniqueness directly from the forced prefix.
[Published PDF, printed p. 16](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=16)

## ASSUMED-UNVERIFIED

Worldwide priority remains unverified. The literature and duplicate search
in the preregistration found no earlier refutation in the checked sources.
[Preregistration #39430](https://github.com/the-omega-institute/trureturing/issues/39430)
