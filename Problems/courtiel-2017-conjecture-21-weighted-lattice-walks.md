---
slug: courtiel-2017-conjecture-21-weighted-lattice-walks
bibkey: courtielmelczermishnaraschel2017weightedwalks
doi: 10.1016/j.jcta.2017.06.008
url: https://arxiv.org/abs/1609.05839v2
triage: theorem
motivation_gids:
  - D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.result
---

# Courtiel–Melczer–Mishna–Raschel’s Conjecture 21 on weighted lattice walks

## Problem

In §5.6.1, p. 30, Conjecture 21 starts “Let S be any step set and a be any
positive weighting.” For arbitrary dimension and finite integer step set,
if there are constants $\alpha_1,\ldots,\alpha_d$ and $\beta$ with
$$
Q_a(x_1,\ldots,x_d;t)=Q(\alpha_1x_1,\ldots,\alpha_dx_d;\beta t),
$$
the conjecture asserts centrality and
$a_s=\beta\prod_{k=1}^d\alpha_k^{\pi_k(s)}$ for all $s\in S$.

Equations (34)–(36) give the origin-walk series and its rescaling. The
coefficient identity ranges over all $d$ natural endpoint exponents and
the natural time degree, including zero and unreachable indices.
Definition 12 compares walks of equal length from a common arbitrary
starting point to a common endpoint. Every vertex of a legal walk lies
in the nonnegative orthant. [Primary source](https://arxiv.org/pdf/1609.05839v2#page=30)

## Motivation

The implication would let the origin series identify the weighting on
every step via the rescaling constants. The counterexample identifies
which step weights can escape that observation.

## Gap

The source does not require an origin walk to see each step. The bounded
literature comparison addresses the root-system case and related
restricted model classes.

## Route

1. In dimension three take the steps $e,-e,A,B,C$, where
   $e=(1,0,0)$, $A=(0,-1,2)$, $B=(0,2,-1)$, and $C=(0,-1,-1)$.
2. Assign weight two to $A$ and one to each other step.
3. From any point on the nonnegative first axis, the steps $A,B,C$
   produce a negative coordinate. Induction keeps every legal origin
   walk on that axis and gives it weight one.
4. At each endpoint exponent and time degree, the summands agree,
   including the zero contribution of every illegal word or word with
   the wrong endpoint. The coefficient identity holds with all scales one.
5. From $q=(1,2,2)$, both $ABCABC$ and $eee(-e)(-e)(-e)$ stay in
   the orthant and return to $q$ in six steps. Their weights are four and one.
6. The loops contradict centrality. The exhibited unit scales would
   also assign weight one to $A$, so the same-scale formula fails there.

## Falsifier

A legal origin word leaving the first axis, a mismatch at any coefficient,
or failure of either interior loop to be legal and return to its start
would invalidate this witness.

## Evidence

The Lean claim quantifies over $d$, a finite set of points in
$\mathbb Z^d$, positive real weights, and real scaling constants. The
same constants occur in both the antecedent and the all-step formula.
The antecedent uses natural powers for endpoint exponents and time. The
consequent uses integer powers for signed step coordinates. For each
degree $n$, functions from $\mathrm{Fin}(n)$ into the step-set subtype
index the finite sum. Input walks for centrality include an arbitrary
common start, and legality tests the initial vertex and every subsequent
vertex. The refutation closes the literal type `result : ¬ claim`.
[Lean source](../D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.lean) ·
[Literature note](../Library/RecurrenceAlgebraic/courtielmelczermishnaraschel2017weightedwalks.md)

## Triage

Tier 1 named conjecture. The Lean theorem refutes unrestricted Conjecture
21 in dimension three with all scales equal to one. Legal origin walks
stay on the first axis, so their series cannot detect the transverse
weights. Legal walks from an interior start can use those steps, and the
two equal-length loops of weights four and one violate centrality.

The root-system case for walks arising from Lie algebras, credited to
Lecouvey and Tarrago, still holds. Proposition 18 gives the forward
direction from central weights of the stated exponential form to the
series rescaling in equation (36). The paper invokes Conjecture 21 to
justify uniqueness of the kernel for every model. The refutation removes
that stated justification. The delivered theorem leaves unsettled the
paper's proposed uniqueness conclusion for the two-dimensional kernel
equation.
[Proposition 18](https://arxiv.org/pdf/1609.05839v2#page=29) ·
[Conjecture 21 and the kernel equation](https://arxiv.org/pdf/1609.05839v2#page=30)

As a separate mathematical consequence outside the Lean endpoint,
unrestricted Conjecture 22 also fails.
Proposition 23 gives the implication from Conjecture 22 to Conjecture 21
for a fixed step set. In this three-dimensional step set, for every
endpoint $i=(i_1,i_2,i_3)$ in the orthant and every $n\ge 1$, the
predecessor $i-A=(i_1,i_2+1,i_3-2)$ lies off the first axis. Its
unweighted origin-walk count is zero, including when it lies outside
the orthant. Thus $\mu_A=1$ and $\mu_s=0$ for $s\ne A$ give a nonzero
solution of equation (37) for this step set. The witness addresses
dimension three and leaves two-dimensional instances of Conjecture 22
unsettled by this argument.
[Conjecture 22 and Proposition 23](https://arxiv.org/pdf/1609.05839v2#page=30) ·
[Proof of Proposition 23, continued](https://arxiv.org/pdf/1609.05839v2#page=31)

[Issue #44012](https://github.com/the-omega-institute/trureturing/issues/44012)

## ASSUMED-UNVERIFIED

Priority for the unrestricted refutation remains unverified. The published
article metadata is indexed under the journal DOI. The text above follows
arXiv v2 and agrees with the author manuscript at Conjecture 21.
[Journal metadata](https://api.crossref.org/works/10.1016/j.jcta.2017.06.008) ·
[Author manuscript](https://hal.science/hal-01368786v2/document)
