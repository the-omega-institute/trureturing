---
slug: kimberling-moses-conjecture-15
bibkey: kimberlingmoses2021offsetdifferences
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=12
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture15
---

# Kimberling–Moses Conjecture 15

## Problem

Clark Kimberling and Peter J. C. Moses state Conjecture 15 in
*Complementary Equations with Advanced Subscripts*, Journal of Integer
Sequences 24 (2021), Article 21.3.3, §4, p. 12. At offset $c$, write
$A^{(c)}$ and $B^{(c)}$ for two strictly increasing sequences indexed
from zero whose ranges partition the positive integers, with $B^{(c)}_0=1$
and $A^{(c)}_n=B^{(c)}_{2n}+B^{(c)}_{4n}+c$ at every index.

Conjecture 15 asserts that for any solution at offset zero, any
solution at offset $3$, and every $n\ge0$, the signed difference
$A^{(3)}_n-A^{(0)}_n$ equals $3$ if $3\mid n$ and
$2$ otherwise. The displayed equations fix both offsets, so the
opening $c\ge0$ imposes no additional condition.
[Journal PDF, §4, p. 12](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=12) · [Library note](../Library/RecurrenceAlgebraic/kimberlingmoses2021offsetdifferences.md)

## Motivation

Section 4 conjectures an exact residue rule from computations through
$N=10000$. The universal assertion requires control at every index and
for every pair of qualifying solutions.
[Preregistration #39434](https://github.com/the-omega-institute/trureturing/issues/39434)

## Gap

Theorem 3, equation (5), gives the exact offset-zero formula. Bogdanov’s
answer also gives that formula and supplies the offset-one bounds used
in the proof of Theorem 7. The comparison of offsets zero and $3$
is posed as Conjecture 15.
[Theorem 3](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=5) · [Theorem 7 proof](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=9) · [Bogdanov’s answer](https://mathoverflow.net/a/342901)

## Route

In the block $7q+1,\ldots,7q+7$, the first sequence takes position $d(q)$
and its complement lists the six remaining entries. At offset zero,
$d(q)=2$ for $3\mid q$ and $3$ otherwise. At offset $3$, $d(q)=5$.
For $B(6q+r)$ with $0\le r<6$, the complement skips the chosen entry
exactly when $d(q)\le r+1$. Dividing $2n$ and $4n$ by six gives the
remainder pairs $(0,0)$, $(2,4)$ and $(4,2)$ according to $n\bmod 3$.
The skip counts verify both recurrences. At a first disagreement
between solutions at the same offset, the ordered complements agree
below the smaller proposed first-sequence value. Both summands for
that value lie in the common prefix, forcing equality. Subtraction
within each block gives the claimed difference.

## Falsifier

A counterexample would give solutions at offsets zero and $3$
and a natural index where the signed difference differs from the
specified branch. The proof covers both residue branches and includes
index zero.

## Evidence

`D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture15`
checks a `Solution` at each fixed offset and an
arbitrary natural index. It casts both sequence values to integers
before subtraction. Its axiom closure is `Classical.choice`,
`Quot.sound`, and `propext`. The Reg mirror binds this theorem.
[Lean](../D5/S1/Recurrence/KimberlingMosesConjectures14To16.lean) · [Blueprint](../Blueprint/D5/S1/Recurrence/KimberlingMosesConjectures14To16.md) · [Reg](../Reg/D5/S1/Recurrence/KimberlingMosesConjectures14To16.lean) · [Frozen state](../Golden/Frozen/state/D5/S1/Recurrence/KimberlingMosesConjectures14To16.lean.json)

## Triage

### What the settlement shows

**Proved in Lean.** The block position gives $A^{(3)}_n=7n+5$. The two
difference values occur at $n=0$ and $n=1$, respectively, so both
are sharp.
[GID D5/S1/Recurrence/KimberlingMosesConjectures14To16.conjecture15](../Blueprint/D5/S1/Recurrence/KimberlingMosesConjectures14To16.md)

**Proved within the Lean module.** `unique_solution` gives
uniqueness of both sequences whenever two solutions exist at the same
nonnegative offset. `blocks_solve` constructs solutions for offsets
$0,2,3,5$. In particular, the comparison above has realized solutions
and applies to every qualifying pair.
[Uniqueness and block construction](../D5/S1/Recurrence/KimberlingMosesConjectures14To16.lean)

**Consequence of the proved comparisons.** Subtracting Conjecture 14
from Conjecture 15 pointwise cancels the common offset-zero sequence
and gives $A^{(3)}_n-A^{(2)}_n=1$ at every natural index. This proves
$m(2)=M(2)=1$ on the printed window and yields
$T(2,1)=\mathbb{N}_0$ and $\Delta(2,1)=\{1\}$, extending the paper’s
separate check through $N=10000$. Whether any other offset has a constant consecutive-offset
difference at every natural index remains unsettled by these proofs.
[Conjecture 14](../Blueprint/D5/S1/Recurrence/KimberlingMosesConjectures14To16.md) · [Conjecture 15](../Blueprint/D5/S1/Recurrence/KimberlingMosesConjectures14To16.md) · [Example 11](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=10)

**Finite-window counterexample.** Example 11 asks whether $c=2$ is
the only offset with $m(c)=M(c)$. The printed extrema range over
$0\le n\le5000$, and the comparison in (11) allows $c\ge1$ with no
upper bound. At each offset $d\in\{20000,20001\}$, the greedy
construction of Program 7.3 produces the complementary sequences.
After $B^{(d)}_0=1$ and $A^{(d)}_0=d+2$, each step appends the next four
unused $B^{(d)}$ entries in order and computes the next $A^{(d)}$ entry,
which exceeds the current $B^{(d)}$ prefix and the preceding
$A^{(d)}$ entry. Since $A^{(d)}_0=d+2$, we have $B^{(d)}_j=j+1$
for $0\le j\le d$. Thus $A^{(d)}_n=6n+d+2$ on the printed window,
where $4n\le20000$. The difference is $1$ throughout that window,
so $m(20000)=M(20000)=1$.
[Equation (11) and Example 11](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=9) · [Program 7.3](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=18)

**Computed in the paper.** Table 3, generated by Program 7.2, gives
$A^{(4)}_n-A^{(0)}_n=2$ at $n=1$ and $3$ at $n=4$. The indices have the
same residue modulo three, ruling out a difference determined by
$n\bmod 3$. In the consecutive-offset comparison,
$A^{(4)}_n-A^{(3)}_n$ equals $1$ at $n=0$ and $0$ at $n=1$.
**Open here.** An all-index description of the offset-$4$ differences
remains unresolved by these proofs.
[Table 3 and equation (11)](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=9)

## ASSUMED-UNVERIFIED

Priority beyond the literature checked in the preregistration remains
unverified.
[Prior work checked](https://github.com/the-omega-institute/trureturing/issues/39434)
