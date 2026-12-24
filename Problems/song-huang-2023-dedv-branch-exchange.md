---
slug: song-huang-2023-dedv-branch-exchange
bibkey: songhuang2023edv
doi: 10.46793/match.89-2.343S
url: https://arxiv.org/abs/2207.03357v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafTransfer
---

# Song–Huang Problem 5.1

## Problem

For every finite simple tree T, does DEDV hold if and only if every
tree obtainable from T by a finite sequence of balanced branch
exchanges is isomorphic to T? Section 2 defines EDV by counts of
smaller-side cut orders. Definition 3.1 allows distinct, possibly
nonadjacent anchors and arbitrary eligible subsets of branch roots
of equal total component order. Section 4 includes the zero-step
sequence.
[Problem 5.1](https://arxiv.org/pdf/2207.03357v1#page=17) · [Issue #45425](https://github.com/the-omega-institute/trureturing/issues/45425)

## Motivation

The frozen leaf-transfer result constructs trees by moving pendant
neighbors and certifies the surviving graph structure. This problem
studies the distinct invariant and reachability relation of balanced
whole-branch transfers. The connection motivates a direct graph
certificate rather than a change of the source operation.

## Gap

The source establishes EDV preservation under each exchange. The
sufficiency direction asks whether a singleton exchange orbit in the
isomorphism quotient forces uniqueness throughout the EDV fiber.
Earlier equiseparability and disconnected-fiber examples do not
by themselves give a singleton orbit.

## Route

Take trees on vertices 0 through 16 with paths

```text
T: 1-0-2   1-5-6-7-8   1-9-10-11   0-3-4   2-12-13-14-15   2-16
U: 0-1-2   0-3-4-5-6   0-7-8-9-10  1-11    2-12-13-14      2-15-16
```

Certify treehood, actual components after each edge cut and the common
EDV (5,4,3,2,0,1,0,1). Their middle degree-three vertices differ in
whether they are adjacent to a leaf. Certify all balanced eligible
subsets from T, using the powersets of eligible neighbors. Each of
the twenty increasing-anchor nonempty choices has an explicit
adjacency-preserving permutation. Empty choices give identity and
reversed anchors give the same exchange. Transport through an
isomorphism and induct on the exchange sequence.

## Falsifier

An eligible balanced choice from T omitted by the finite certificate,
a mismatch of the cut sets or a failure of the displayed permutations
would invalidate the route. A graph isomorphism between T and U or a
difference of their EDVs would invalidate the witness.

## Evidence

The finite certificate is expressed against Mathlib's SimpleGraph and
IsTree. The closed claim explicitly quantifies over all tree orders and
all same-order tree pairs. The checked negation uses the witness T and
its EDV mate U. The source is D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.lean.

## Triage

Theorem-level external named problem. The published question retains
both implications in the closed claim. Its sufficiency direction has
a finite counterexample. The literature boundary is set out in the
cited Library note.

### What the settlement shows

- **Proved.** In the isomorphism quotient, the exchange orbit of T is
  a singleton although its EDV fiber also contains the distinct class
  of U. Equal-order branch exchanges preserve EDV (source Lemma 3.1),
  so each orbit lies in one fiber. The finite certificate shows that
  this fiber has disconnected exchange orbits, which defeats the
  sufficiency direction of Problem 5.1.
  `D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.result`
- **Proved in the source.** Necessity survives by Lemma 4.1. If T is
  DEDV, every reachable tree has the same EDV by Lemma 3.1 and hence
  is isomorphic to T. The exchanges exhibited in Example 3.1 and
  Figures 6–7 retain their validity. The formulas for EDV-based indices
  in Section 6 depend on the cut histogram itself.
  [Song–Huang, Lemmas 3.1 and 4.1, §§5–6](https://arxiv.org/pdf/2207.03357v1)
- **Proved by definition.** If the exchange orbit of a tree exhausts its
  EDV fiber in the isomorphism quotient, singleton reachability also
  implies DEDV for that tree by definition. The counterexample shows
  that the exhaustion condition cannot hold for every tree under
  Definition 3.1.
- **Open.** Song–Huang's Remark 5.2 asks for conditions on transformations
  that generate the entire EDV class. Definition 3.1 alone fails that
  generation requirement on the witness fiber. Conditions on more
  general transformations that achieve this generation remain open here.
  The certificate covers T's singleton orbit, the equality of EDVs and
  nonisomorphism. U's orbit, the general family, minimum witness order
  and global classification lie outside its scope.
  [Song–Huang, Remark 5.2](https://arxiv.org/pdf/2207.03357v1#page=17)

## ASSUMED-UNVERIFIED

Minimum witness order, general classification of all singleton orbits
and publication priority beyond the bounded searches remain unverified.
