---
slug: archer-circular-1432
bibkey: archer2024pattern
doi: 10.48550/arXiv.2408.15000
url: https://arxiv.org/abs/2408.15000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/RotationAvoidance/RotationAvoidanceCircular.all_cuts_iff_cycle_avoidance
  - D5/S3/Combinatorics/RotationAvoidance/RotationAvoidanceEnumeration.ascending_count
---

# Circular 1432 avoidance with a decreasing-pattern restriction

## Problem

Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves and Millie Jeske
identify the open case in *Pattern-restricted cyclic permutations with a
pattern-restricted cycle form*, arXiv:2408.15000v1, §4, p. 15. The
pre-registration quotes the passage below. The coordinator subsequently
verified it directly against the original v1 text. [arXiv v1, §4](https://arxiv.org/html/2408.15000v1#S4) · [arXiv v1, p. 15](https://arxiv.org/pdf/2408.15000v1#page=15) · [Issue #47909](https://github.com/the-omega-institute/trureturing/issues/47909)

> we enumerate cyclic permutations that avoid the decreasing pattern
> $\delta_k = k(k-1)\ldots21$ such that every cyclic rotation of its cycle
> form avoids a pattern $\tau$ of length 4, with the exception of
> $\tau = 1432$, which also remains open.

Section 4 requires avoidance in every cyclic rotation of the cycle form
for the $1432$ case. Section 2 poses a separate $321$ question using the
one standard cycle form. The Lean target follows the all-rotations
convention in §4. [arXiv v1, §4](https://arxiv.org/html/2408.15000v1#S4) · [arXiv v1, §2](https://arxiv.org/html/2408.15000v1#S2)

The Tier 2 scope is to determine $a^\circ_{n,k}(1432)$ for every $n,k \ge 1$.
Count each permutation $\pi$ of $[n]$ that consists of a single cycle once.
Its one-line word $\pi(1)\cdots\pi(n)$ must have no strictly decreasing
subsequence of length $k$. Every rotation of the cycle word
$(1,\pi(1),\ldots,\pi^{n-1}(1))$ must avoid $1432$. An occurrence uses
four increasing positions whose entries have relative ranks $1,4,3,2$.

The paper poses the enumeration question. The six-regime formula below
is the adopted resolution from the pinned Lean4Human target. Set
$m=\max(0,n-2)$. [Pinned Lean target](https://github.com/lean4human/L4H-20261209-055011-1ED7-ArcherCyclicDecreasing1432AllRotationsCount/blob/cc44e50aa6c9afdb5a811395e73904716326a0cf/lean/targets/proposition/Target.lean)

| Regime | Candidate count |
| --- | --- |
| $k=1$ | $0$ |
| $k=2$ | $1$ if $n=1$, and $0$ otherwise |
| $k=3$ | $1+\left\lceil m^2/2\right\rceil$ |
| $k=4$, $1\le n\le 2$ | $1$ |
| $k=4$, $n\ge 3$ | $2^{n-1}-\left\lceil 3m/2\right\rceil$ |
| $k\ge 5$ | $2^n+1-2n-\binom n3$ |

The Lean formulas use natural-number arithmetic. Subtraction truncates at
zero, division rounds down, and $\binom n3=0$ for $n<3$. The two ceilings
are encoded as `(m ^ 2 + 1) / 2` and `(3 * m + 1) / 2`. When $k>n$, the
one-line condition is vacuous. The frozen formula returns zero at $k=0$.
The theorem quantifies only over positive $n$ and $k$.

## Motivation

The existing circular avoidance bridge identifies all cuts with avoidance
in every cycle rotation. The existing ascending-pattern count supplies the
unrestricted circular total after a pattern rotation and symmetry. This
total gives the starting count for $k=4$ and the full count for $k\ge5$,
once the successor restrictions have been proved.

## Gap

The unrestricted total leaves the effects of the one-line restriction at
$k=3$ and $k=4$ to be determined. The pre-registration records a bounded
screen of arXiv, Zenodo, repository sources and GitHub issues and PRs that
found no exact answer. Pan's two papers cover the adjacent Pell case and
questions about the standard cycle form. [Screen in issue #47909](https://github.com/the-omega-institute/trureturing/issues/47909) · [Pan, Pell case](https://arxiv.org/abs/2409.17482) · [Pan, standard cycle form](https://arxiv.org/abs/2505.02045)

## Route

1. `ArcherRootedCycleBridge` gives a bijection between single cycles and
   cycle words rooted at the minimum. The inverse sends each entry to its
   successor, with the last entry sent back to the root. The all-rotations
   test reduces to avoiding $321$ and $2143$ in the tail after the root.
   `ArcherAvoiderClassification` shows that this is equivalent to having
   two consecutive increasing position blocks or interleaving two increasing
   value intervals.
2. `ArcherCyclicTotalCount` rotates the forbidden pattern $1432$ to $4321$
   in the circular test and uses symmetry to pass to $1234$. Rooting at the
   minimum reduces that count to the known count for ordinary $123$ and
   $3412$ avoiders. `ArcherDecreasingCutoff` shows that each of the two
   rooted classes has no decreasing sequence of five successors in
   increasing source order. A longer decreasing subsequence would contain
   one of length five.
3. `ArcherBinarySideEncoding` uses a binary word to encode each rooted
   class after setting aside the increasing rooted word. The position
   encoding assigns bits to labels according to their blocks. The value
   encoding assigns bits to positions according to their value intervals.
   `ArcherPositionCutoffs`, `ArcherValueCutoffs` and
   `ArcherValueBinaryCutoffs` translate the decreasing-subsequence tests
   into conditions on these bits, including the wrap to the root.
   `ArcherBinaryPositionGrammar` and `ArcherBinaryValueGrammar` describe
   the resulting runs. For $k=3$ the position-side words are
   $0^{a+1}(10)^{q+1}0^b$ and the value-side words are
   $0^{a+1}(10)^q1^{d+1}0$, with nonnegative run parameters. For $k=4$
   each side's exclusions are the words beginning with $0$ and ending
   with $1$ after removing the exceptions $0^{a+1}(10)^q1^{d+1}$.
   `ArcherBinaryRunCounts` and
   `ArcherSideCardinalityTransfer` give $\lfloor(n-1)^2/4\rfloor$ survivors
   on each side for $k=3$ and $2^{n-2}-\lfloor n^2/4\rfloor$ exclusions on
   each side for $k=4$, with the latter count used for $n\ge3$.
4. `ArcherBlockOverlap` shows that a word in both classes, other than the
   increasing rooted word, is uniquely given by swapping two adjacent
   nonempty intervals in the increasing word. `ArcherOverlapCutCounts` and
   `ArcherOverlapCounts` count the swaps that survive at $k=3$ and those
   excluded at $k=4$. The respective counts are $n-2$ and
   $\binom{n-1}{3}-(n-3)$, with natural subtraction.
5. `ArcherCountAssembly` counts the union of survivors at $k=3$ and adds
   the increasing rooted word once. At $k=4$ and $n\ge3$ it subtracts the
   union of exclusions from the unrestricted total, using the overlap in
   both cases. It handles $n=1,2$ directly at both cutoffs.
   `ArcherCountingArithmetic` reduces the resulting natural-number
   expressions to the closed forms.
   `ArcherExactCountRanges` handles $k=1$, where any entry is an
   occurrence, and $k=2$, where the identity is the only one-line avoider
   and is a single cycle only at $n=1$. It also combines the length-five
   cutoff with the unrestricted total. `ArcherSideCardinalityTransfer`
   supplies the four side counts and closes the positive-$n$, positive-$k$
   target.

## Falsifier

Any positive pair $(n,k)$ for which the exact count differs from the table
refutes the candidate formula and leaves the enumeration question to be
answered. A check can enumerate cycle words rooted at $1$, recover the
one-line successor permutation, test its decreasing subsequences, and
test $1432$ in all rotations.

## Evidence

- After pre-registration, the coordinator reran the duplicate screen
  against repository base `5579f8460ee001c9a5a691fa1d9894421159502e`.
  Searches with `git grep` for `Avoids1432`, `1432InEveryRotation`,
  `circular` near `1432`, and `2408.15000` found
  `ArcherCyclicDefs` and the separate Problems entries for 4123 and
  4132/1324. The screen of Mathlib's `Mathlib/Combinatorics` at
  `56a005855ea17e0b0958f73ec801ae140b0a1679` returned no hits for the exact
  1432 family or signature keywords. The result is limited to those
  revisions, search terms and scopes. [ArcherCyclicDefs](https://github.com/the-omega-institute/trureturing/blob/5579f8460ee001c9a5a691fa1d9894421159502e/D5/S3/Combinatorics/ArcherCyclicDefs.lean) · [4123 entry](https://github.com/the-omega-institute/trureturing/blob/5579f8460ee001c9a5a691fa1d9894421159502e/Problems/archer-cyclic-4123-1324-tetranacci.md) · [4132/1324 entry](https://github.com/the-omega-institute/trureturing/blob/5579f8460ee001c9a5a691fa1d9894421159502e/Problems/archer-cyclic-4132-1324-padovan.md) · [Mathlib Combinatorics](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics)
- Issue #47909 records the pre-registration and the upstream frozen
  `wishpool_target_prop` at commit
  `cc44e50aa6c9afdb5a811395e73904716326a0cf`. The local copy of that target
  has SHA-256 digest
  `7c4056f868968b603d07f9de48206a831abd1f04d6ee08326391776518cbc8d5`.
  [Pre-registration](https://github.com/the-omega-institute/trureturing/issues/47909) · [Pinned Lean target](https://github.com/lean4human/L4H-20261209-055011-1ED7-ArcherCyclicDecreasing1432AllRotationsCount/blob/cc44e50aa6c9afdb5a811395e73904716326a0cf/lean/targets/proposition/Target.lean)
- At baseline `4ede17002e9217c4c6e534c06ffa756d7ab52d3b`, scoped `make lean`
  for `D5.S3.Combinatorics.RotationAvoidance.ArcherSideCardinalityTransfer`
  exited 0 with 3173 jobs. The scoped report lists
  `Classical.choice`, `Quot.sound` and `propext` for the baseline theorem
  `ArcherCyclic1432.wishpool_target`. The post-rename scoped proof at
  checkpoint `57eba8249943d0385be209e86df8d468d4f3be83` shows that the
  exact pinned frozen `Target.lean` elaborates together with the repository
  import. The local check reports `wishpool_solution : wishpool_target_prop`
  with standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The source comparison checks the avoidance conventions by reading the
paper alongside the Lean definitions. The build and axiom evidence apply
to the baseline and post-rename checkpoint named above.

## Triage

`theorem` for the exact Tier 2 enumeration. The baseline proof covers all
six regimes for positive $n$ and $k$. The mechanism is the pair of rooted
classifications, the successor cutoffs and the correction for their
overlap. The endpoint's frozen record has been deposited. Preliminary
independent review passed at head `4ecac459f64d51af14138a591c23a6fbb373047e`.
Reg registration, final independent review and submission on the
Lean4Human site are pending.

### What the settlement shows

**Proved** — `D5/S3/Combinatorics/RotationAvoidance/ArcherSideCardinalityTransfer.wishpool_target`
gives the exact counts in all six rows above for every positive $n,k$.
This fills the quoted $\tau=1432$ exception in §4. Rooting each single
cycle at $1$ counts it once. Testing all rotations forces the tail to
avoid both $321$ and $2143$, giving the two classes in the Route.
Reading successors in increasing label order recovers the one-line word.
The binary run counts count survivors at $k=3$ and exclusions at $k=4$.
Correcting for the adjacent interval swaps shared by the two classes
prevents double counting in each calculation.

**Proved upper bound** — In both classes the successors admit no decreasing
subsequence of length five. Thus for every $n\ge1$ and every $k\ge5$,
all $2^n+1-2n-\binom n3$ single cycles avoiding $1432$ in every rotation
survive the one-line test.

**Proved sharpness** — At $n=5$ the same theorem gives
$a^\circ_{5,4}=16-5=11$ and $a^\circ_{5,5}=32+1-10-10=13$.
The two cycles lost at $k=4$ each attain decreasing length four.
Five is therefore the least uniform cutoff over all positive sizes.

**Open here** — Testing $1432$ only in the standard cycle form rooted at
$1$ leaves the other rotations unchecked. The two-class reduction uses
those checks. Counts for that single-root test and extensions to other
patterns $\tau$ lie outside this result. The other length-four cases
retain their separate justification in §4. “Open here” describes the
scope of this proof and makes no claim about the wider literature.

## ASSUMED-UNVERIFIED

Whether an exact answer exists outside the recorded searches remains
undetermined by those searches.
