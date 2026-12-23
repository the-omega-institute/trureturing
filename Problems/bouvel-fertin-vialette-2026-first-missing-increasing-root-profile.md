---
slug: bouvel-fertin-vialette-2026-first-missing-increasing-root-profile
bibkey: bouvelfertinvialette2026increasing
doi: 10.48550/arXiv.2612.05879
url: https://arxiv.org/abs/2612.05879v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification.result
---

# The first missing increasing-root profile

## Problem

Bouvel, Fertin and Vialette, *Equitable Increasing Decompositions of
Permutations*, arXiv:2612.05879v1, §5.2, p. 33. [Source](https://arxiv.org/html/2612.05879v1#S5.SS2.p4)

> For which positive integers $n$ does every upward-closed subset of $P(n)$ correspond to $E^\ast(\pi)$ for some $\pi\in S(n)$? Otherwise, can the realizable increasing-root profiles be characterized in terms of the divisor lattice of $n$? Can the structure of permutations realizing certain root profiles be characterized?

The proposition settled here is that every upset is realizable at every
positive length. Write $P(n)=\{k:k\mid n,\ 1<k<n\}$ in the divisibility order.
For $\pi\in S(n)$, a count $k$ belongs to $E^\ast(\pi)$ when the actual
positions of $\pi$ partition into $k$ parts of size $n/k$, with values strictly
increasing in position order within each part.

## Motivation

Divisor refinement in Lemma 5.1 makes upward closure necessary. The first
failure identifies where this necessary condition ceases to suffice.

## Gap

The source supplies the empty and full profiles, all eight profiles at
length twelve in Table 2, selected small cases and a prime-power reduction.
The scope of the repository and literature search is recorded in [#40731](https://github.com/the-omega-institute/trureturing/issues/40731).

## Route

In a hereditary family on a nonempty finite ground set, equal partitions
into two and three members imply equal partitions at every divisor count
$k\ge 2$. Splitting handles even counts. For odd counts above three, the
intersections of the two parts with the three parts supply small pieces so
the remainders split into equal parts. Increasing position sets form a
hereditary family. At length thirty the two-root and the three-root therefore
force a five-root.

For the positive direction, take ascending blocks in skew order followed
by an ascending tail of higher entries. With part size $t=n/k$, a root
exists exactly when $\sum_i\lceil w_i/t\rceil\le k$, where $w_i$ is the
width of block $i$. Each part meets at most one skew block. Assign disjoint
part labels to the blocks up to their capacity and fill the remaining slots
with the tail. This yields actual permutations for the candidate profiles.
Divisor refinement and the five-root implication give the exclusions.

## Falsifier

At $n=30$, the upset $\{2,3,6,10,15\}$ contains the counts two and three
and omits five. A permutation with exactly this profile would both have and
lack a five-root. The lower-length coverage establishes that this failure
is the first one.

## Evidence

- `D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification.result` is the kernel-checked negation of the bounded
  classification defect. Its clauses cover every positive length below
  thirty, the exact criterion at thirty and both set cardinalities.
- `D5/S3/Combinatorics/Permutation/IncreasingRoots/ProfileObstruction.result` excludes the specified upset at thirty.
  `D5/S3/Combinatorics/SetFamily/UniformPartition.all_uniform_partitions_of_two_three` gives the hereditary
  implication with its nonempty ground set and $k\ge 2$ hypotheses.
- The two literal refutation results have the designated refutation
  exemption. The hereditary theorem's typed registration remains
  unresolved with a null certificate. The pinned Inspector reports
  `IE-C050 ClosedTruthReadout`, `reason=unclassified_form` and
  `rule=source.dictionary_or_proof_coordinate` at the `DecidableEq`
  dictionary coordinate 1. [Audit issue #40745](https://github.com/the-omega-institute/trureturing/issues/40745)

## Triage

### What the settlement shows

- **Refuted.** Universal realizability over all positive lengths fails.
  **Proved** by the clauses of `ExactClassification.result`: every upset
  occurs for $1\le n<30$. At $n=30$ a profile occurs exactly when it is
  a proper-divisor upset other than $\{2,3,6,10,15\}$. Exactly 17 of
  the 18 upsets occur, counted as distinct profiles.
- **Proved.** The hereditary partition implication and its length-thirty
  specialization explain the failure: closure under divisor refinement
  does not record the joint constraint from the two initial partitions.
- **Open here.** The complete classification over all lengths and the
  characterization of individual realizing permutations. The squarefree
  classification, the obstruction with at least four distinct primes and
  the general Hall-based additive closure belong to [#40740](https://github.com/the-omega-institute/trureturing/issues/40740).

## ASSUMED-UNVERIFIED

The literature screen is bounded to the source and the search surfaces in
[#40731](https://github.com/the-omega-institute/trureturing/issues/40731).
Publication priority and the discrepancy between the Inspector registration
reading and the hosted nonblocking warnings remain unverified.
