---
slug: cunden-facchi-la-scala-ligabo-zyczkowski-2026-first-block-injectivity
bibkey: cundenetal2026sudoq
doi: 10.48550/arxiv.2611.29420
url: https://arxiv.org/abs/2611.29420v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.result
---

# First-block injectivity for higher-order quantum Sudoku

## Problem

Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò and
Karol Życzkowski ask in arXiv:2611.29420v1, §9 Question (1), p. 24, “Do
Theorems 3.1, 4.5 and 7.2 have analogues for $N\ge3$?” Theorem 7.2(1),
p. 15, states “$P\equiv P'$ if and only if $p=p'$.”

The direct injectivity implication asks, at a given block side $N\ge3$,
whether for every two labelled $N^2\times N^2$ arrays of rank-one
orthogonal projections whose rows, columns and blocks sum to the
identity, equality of every ordered first-block probability implies
equivalence by one unitary at all original cell labels. The declaration
`claim` states that there is at least one such side at which the
implication holds universally. Its negation rules out each side.
[Fixed original](https://arxiv.org/pdf/2611.29420v1) · [Library note](../Library/HilbertOperators/cundenetal2026sudoq.md)

## Motivation

The first-block readout retains the common-unitary class at side two.
The higher-order implication asks whether those same measurements
suffice for reconstruction in larger dimensions.

## Gap

The source establishes the side-two result and poses the higher-order
question. The inspected tensor construction, finite-frame equivalence
results and multipartite state examples do not address this quantified
injectivity claim for labelled quantum Sudoku. The filing records the
source and search scope. [Preregistration #35794](https://github.com/the-omega-institute/trureturing/issues/35794)

## Route

Use the paired coordinate basis on $(\mathbb Z/N\mathbb Z)^2$. In cell
$(a,b;c,d)$ set $\psi=e_{b+c}\otimes V_c e_{a+d}$, where
$V_1=I+(i-1)J/N$ for the all-ones matrix $J$, and $V_c=I$ for $c\ne1$.
Take $P=\psi\psi^*$ and take $Q$ by entrywise conjugation in that basis.
Each matrix $V_c$ is unitary. In a row, column or block, reindex the
free coordinates by the two output basis labels. Summing the
outer products then gives identity in each unit.

## Falsifier

The two grids agree on $\operatorname{tr}(P_uP_v)$ and
$\operatorname{tr}(Q_uQ_v)$ for every labelled pair $u,v$. The ordered
first-block probabilities are these pair traces with the first label
chosen as $((0,s),(0,t))$. For the ordered cells
$(0,0;0,0),(0,-1;1,0),(0,0;0,1),(0,-1;1,1)$, the four-factor trace on
$P$ has imaginary part $2(N-2)/N^3>0$. Its value on $Q$ is its complex
conjugate. A common unitary would preserve the four-factor trace.

## Evidence

The Lean construction `counterexample` exposes the two explicit grids
and certifies both Sudoku predicates, cell trace normalization, equality
of ordered probabilities, equality of all labelled pair traces, the
four-factor trace obstruction and common-unitary inequivalence. The
declaration `result` gives the literal negation of `claim`.
[Canonical Lean source](../D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.lean)

The declarations `IsSudoku`, `CommonUnitary`, `firstBlockProbabilities`,
`cycleTrace` and `Collision` all require `[NeZero N]`. At `N = 0`, `ZMod 0`
is infinite. The claim's exact `N ≥ 3` hypothesis supplies this instance.
[Blueprint scope](../Blueprint/D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.md)

## Triage

Tier 1. The direct injectivity clause arises from an explicit question
in the 2026 preprint.

- **Proved ($N\ge3$).** Entrywise conjugation preserves every labelled
  pair trace because each is a real squared overlap. It reverses the
  nonzero imaginary part of the ordered four-projector trace in
  [Falsifier](#falsifier), which any common unitary would preserve.
  Even the full labelled pair-trace table fails to determine the
  common-unitary class at every such side.
- **Proved in the paper ($N=2$).** Theorem 7.2(1) gives equivalence at
  the original cell labels exactly when the ordered first-block
  probabilities agree. Its side-two conclusion stands, and the
  imaginary part used here vanishes at that side.
  [Fixed original, p. 15](https://arxiv.org/pdf/2611.29420v1#page=15)
- **Unsettled here.** This collision leaves the higher-order convex
  interpolation analogue of Theorem 7.2(2), the other analogues in §9
  Question (1), and the image characterizations asked for in §9
  Question (2) outside this settlement. For $N=2$ in the first-block
  basis, Remark 7.5 gives the image of the five-square model.
  [Fixed original, §9](https://arxiv.org/pdf/2611.29420v1#page=24)

## ASSUMED-UNVERIFIED

Literature completeness outside the inspected sources is unverified.
The scope is Theorem 7.2(1)'s direct higher-order injectivity implication
and the stronger equality of all labelled pair traces in the same
witnesses. Section 9's other formulation and image questions have
separate conclusions.
