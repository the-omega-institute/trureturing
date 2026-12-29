---
slug: stirling-displacement-distribution
bibkey: colmenarejo2024lucky
doi: 10.48550/arXiv.2403.03280
url: https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.html
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum.result
---

## Problem

Problem 5 in §6 of Colmenarejo, Dawkins, Elder, Harris, Harry, Kara, Smith
and Tenner's *On the lucky and displacement statistics of Stirling
permutations* asks for the set of attainable displacement compositions. For
order $n$, let $Q_n$ consist of words with two copies of each label from 1 to
$n$, with only larger labels between the two copies. Read the word $w$ in
arrival order as parking preferences. Each car takes the first vacant spot at
or above its preference. The list $\operatorname{dis}(w)$ records, in arrival
order, how far each car parked above its preference. The target is
$\{\operatorname{dis}(w)\mid w\in Q_n\}$ for every order $n$. Its cardinality
gives the number of distinct compositions.
[Problem 5, arXiv:2403.03280v1 §6](https://arxiv.org/html/2403.03280v1#Thmproblem5)

## Motivation

The frozen journal Problem 48 result
`D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum.result` shows that at
every positive order $n$, each count from $n$ to $2n-1$ occurs as the number
of nonzero entries in a displacement composition. This describes which counts
of unlucky cars can occur. Problem 5 asks which full lists occur, including
the positions and magnitudes of their entries.

## Gap

The paper gives constraints such as a first entry of zero and a total
displacement of $n^2$ for positive orders. The frozen spectrum theorem gives
witnesses for the possible nonzero-entry counts. To decide membership in the
image for an entire list, the insertion step needs to track which cars parked
above the old largest label. That information determines which old
displacements change and how far the two new cars move.

## Route

Keep the overflow mask $b$ and the displacement list $d$ for each reachable
state of order $n$. The $i$th bit is one when car $i$ parks above $n$. Start
at order zero with two empty lists and weight one. For each of the $2n+1$
cuts, let $r$ be the number of ones before the cut. Insert $r,r+1$ into
$d$ at the cut and add two to the old suffix entries whose bits are one.
Preserve the other old entries. For the new mask, insert two ones into $b$
at the cut and clear the first one of the resulting list.

The inserted pair has preference $n+1$. Old assignments at or below $n$
are preserved, and overflow assignments fill consecutive spots in arrival
order. The new cars take spots $n+r+1$ and $n+r+2$, and old overflow cars
after the cut advance by two spots. The first arrival above $n$ now parks
at the new cutoff $n+1$. Deleting the adjacent largest pair recovers the
smaller word and the cut uniquely, so each cut contributes the full weight
of its predecessor and contributions to the same successor add.

The proposed Lean declarations `displacementSupport` and
`displacementWeight` project the reached states to displacement lists and
sum the weights above each list, respectively. Writing `Word n` for $Q_n$,
the proposed `result` has this type.

```lean
theorem result (n : Nat) :
    displacementSupport n = Finset.univ.image (fun w : Word n => dis w.val) ∧
      ∀ d : List Nat, displacementWeight n d =
        (Finset.univ.filter (fun w : Word n => dis w.val = d)).card
```

Taking the cardinality of the first equality counts distinct compositions.
The second equality counts each fibre, including weight zero for an
unattained list.

## Falsifier

A word and cut whose directly parked successor disagrees with the predicted
mask or displacement list would refute the insertion update. An attainable
list missing from the support, a supported list with no realizing word, or a
weight differing from the direct fibre count would refute the corresponding
theorem clause. At order zero the empty list must be the unique attainable
list and have weight one.

## Evidence

Direct Stirling word generation and greedy parking agreed with the weighted
recurrence on every joint state count and displacement fibre count through
order 7. At order 7 both gave 135,135 words, 107,289 joint states and 91,209
distinct lists. At order 3 both gave 14 distinct lists, including
$(0,1,0,1,3,4)$ with weight two.
[Finite checks in #47992](https://github.com/the-omega-institute/trureturing/issues/47992#issuecomment-8184439981)

The scratch Lean assembly proves the unconditional insertion update, the
support equality and its cardinality consequence, and the equality for
every fibre, for all natural orders. Its Lean 4.35.0 check exited zero and
reported only `propext`, `Classical.choice` and `Quot.sound` for those
theorems. The proposed promotion combines the support and fibre equalities
in `D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.result`.
The cited check is scratch proof evidence. Canonical verification and
acceptance on `dev` are pending for this declaration.
[All-order Lean proof in #47992](https://github.com/the-omega-institute/trureturing/issues/47992#issuecomment-8185404921)

## Triage

`theorem` for Problem 5. The typed resolution claim targets only Problem 5.
The fibre equality also answers the enumeration part of Problem 6. The
orbit question is outside the scope of this dossier.
[Problem 6, arXiv:2403.03280v1 §6](https://arxiv.org/html/2403.03280v1#Thmproblem6)

## ASSUMED-UNVERIFIED

Literature completeness, novelty and priority remain unverified. The local
checks establish the reported scratch proof scope. Canonical verification
and freezing of the proposed declaration are pending.
