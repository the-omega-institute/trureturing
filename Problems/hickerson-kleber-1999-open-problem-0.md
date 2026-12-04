---
slug: hickerson-kleber-1999-open-problem-0
bibkey: hickersonkleber1999subtractingsquares
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.result
---

# Hickerson–Kleber Open Problem 0

## Problem

Dean Hickerson and Michael Kleber, *Reducing a Set by Subtracting Squares*,
*Journal of Integer Sequences* 2 (1999), Article 99.1.4, §4, ask:

> Find necessary and sufficient conditions on a multiset of integers
> {a₁, ..., aₖ} so that r({n+a₁, ..., n+aₖ}) = 0 for all n.

A move consumes two occurrences with values $a,b$ and inserts $|a^2-b^2|$.
The function $r$ gives the least attainable singleton value. The input
multiset is nonempty and the shift $n$ ranges over all signed integers.
A singleton retains its signed value. [Original article](https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html)

## Motivation

The question asks for a criterion that works with repeated entries, mixed
signs and arbitrary cardinality. The proof replaces the quantifier over
shifts with a single explicit test and gives a finite arithmetic recurrence
for deciding that test. [Preregistration #39398](https://github.com/the-omega-institute/trureturing/issues/39398)

## Gap

Hickerson and Kleber supply the finite family of signed reduction polynomials
and the argument that an input with infinitely many successful shifts must
have an identically zero tree polynomial. Their identity criterion already
permits symbolic enumeration. The height bound, explicit test shift and
divisor-table equivalence give a bounded numerical criterion over the full
multiset domain. Shen and Wu settle Open Problem 1 and classify universal
consecutive intervals. The literature screen for the full multiset criterion
is recorded in the preregistration. [Original article, §4](https://cs.uwaterloo.ca/journals/JIS/HICKERSON/hickerson.html) · [Shen–Wu v1](https://arxiv.org/html/2609.00098v1) · [Preregistration #39398](https://github.com/the-omega-institute/trureturing/issues/39398)

## Route

For a nonempty multiset $A$, let $k$ be its cardinality with multiplicity,
$B$ its multiset of normalized offsets $b=a-\min A$, and $D=\max A-\min A$.
Write $R=D+1$, $H=\lfloor k/2\rfloor$, and
$T=1+(2R)^{2^{H-1}}$, with natural subtraction in the exponent.
In both criteria universality requires even $k$. The tree criterion requires
a full binary tree with leaves exactly $B$, height at most $H$, and value zero
at $T$. Each leaf evaluates to $T+b$, so the tested shift on $A$ is
$T-\min A$. Height is zero on leaves and one plus the maximum child height
at a fork.

The coefficient of $X^{2^i}$ modulo two counts the parity of the leaves at
depth $i$. In an identity tree these counts are even at every level. The
resulting internal-vertex counts imply $2h\le k$ for a tree of height $h$.
At the test shift, nonnegative polynomial majorants bound each coefficient of
either signed comparison of the root's children strictly below $T$ in absolute
value. If a comparison vanishes at $T$, reduction modulo $T$ forces its constant
coefficient to vanish. Iterating this step forces every coefficient to vanish
and gives an identity tree, which works at all signed shifts.

For the arithmetic criterion, set $U_j=(T+D)^{2^j}$ and use subvectors of the
multiplicity vector $m$ of $B$. Let $E_j(q)$ be the vectors admitted at level
$j$ and value $q$. Entries outside $0\le q\le U_j$ are empty. At level zero,
$E_0(T+b)$ contains the unit vector for $b$ and all other entries are empty.
At each next level keep the earlier entries and add the following sums subject
to componentwise capacity $m$.

- At zero, sum two vectors from $E_{j-1}(u)$ for $0\le u\le U_{j-1}$.
- For $0<q\le U_j$, use all integer pairs $1\le d\le e\le q$ with $de=q$
  and $d\equiv e\pmod 2$. Sum vectors from $E_{j-1}((e+d)/2)$ and
  $E_{j-1}((e-d)/2)$.

Both occurrences consume capacity even when the vectors coincide. The positive
rule orders the nonnegative child values and factors their difference of
squares into their difference and sum. Induction on height proves the table
equivalence. The arithmetic test is even $k$ and $m\in E_H(0)$.

## Falsifier

A nonempty multiset whose minimum is zero at every signed shift but fails
either criterion, or a multiset passing either criterion with a signed shift
whose minimum differs from zero, would falsify the equivalences. Odd sizes,
including singletons, fail universality. The empty multiset is outside the
minimum's domain.

## Evidence

The frozen theorem
`D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero.result`
quantifies over every nonempty integer multiset. Its two biconditionals use
`AuthorUniversal`, which states that zero is least among the attainable
singleton values for each signed shift. They give the bounded tree and
`Table` criteria with the same normalization, diameter, height and cutoff.
The theorem's axiom closure is `Classical.choice`, `Quot.sound`, and
`propext`. The escape audit has a compiled scratch realization. Enrolled
template binding, source selection for both occurrences of `AuthorUniversal A`
under the four let binders, and current binding evidence remain open.
[Registration issue #39417](https://github.com/the-omega-institute/trureturing/issues/39417)

## Triage

Tier 1, `Proved` by the two necessary-and-sufficient conditions in the frozen
theorem. The settlement has `admission_basis: open-problem-resolution` and
`proof_shape: content`. The live proof uses the parity height bound,
coefficient separation at the explicit cutoff and the height induction for
the divisor recurrence. The theorem is general and `utility: none` applies
to the module. The table gives a finite decision criterion. A uniform closed
classification and efficient worst-case complexity remain outside the
settlement. [Preregistration #39398](https://github.com/the-omega-institute/trureturing/issues/39398)

## ASSUMED-UNVERIFIED

The literature search recorded in issue #39398 covers the original article,
its review, OEIS A038122 and Shen–Wu v1. Worldwide priority for the explicit
cutoff and divisor-table criterion remains unverified.
[Preregistration #39398](https://github.com/the-omega-institute/trureturing/issues/39398)
