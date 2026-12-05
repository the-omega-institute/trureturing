---
slug: hussain-2026-membership-depth-question-4
bibkey: hussain2026decisiontrees
doi: 10.48550/arXiv.2611.27454
url: https://arxiv.org/abs/2611.27454v1
triage: theorem
motivation_gids:
  - D5/S3/Observer/Budget/HussainMembershipDepth.result
---

# Hussain Question 4 on deterministic and arbitrary membership depth

## Problem

Shahid Hussain, *Decision trees for subword-closed languages over arbitrary
finite alphabets*, arXiv:2611.27454v1, §6, Question 4:

> Do $h^{\mathrm{md}}_L(n)$ and $h^{\mathrm{ma}}_L(n)$ coincide for every subword-closed language $L$ and every $n$?

The alphabet is finite with at least two letters, $L$ is closed under
scattered subwords, and $n\ge 1$. Membership is decided on all of
$\Sigma^n$. Every input has a compatible complete path, and every such
path gives its correct membership label. Depth counts query nodes on
the longest complete path. Both depths are zero for an empty member slice.
[Question 4](https://arxiv.org/html/2611.27454v1#S6.I1.i4.p1.1) · [Definitions and Proposition 1](https://arxiv.org/html/2611.27454v1#S2)

## Motivation

The question asks whether scattered-subword closure forces equality between
adaptive decision-tree depth and the largest minimum certificate size for a
length slice under the paper's membership conventions.

## Gap

Hussain reports equality in the examples considered in the paper. Buhrman
and de Wolf give the Boolean dual of the separating function in Example 2
of their decision-tree survey. The preregistration and bounded literature
check identify the transfer to Hussain's subword-closed membership model as
the specific question addressed here. [Survey](https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf) · [Issue #38754](https://github.com/the-omega-institute/trureturing/issues/38754)

## Route

Take the scattered-subword closure of the length-four binary words having
two ones in at least one of the disjoint pairs $(0,1)$ and $(2,3)$.
An equal-length scattered subword is the original word, so membership at
length four is exactly $(x_0\land x_1)\lor(x_2\land x_3)$.

Two ones in a pair certify acceptance. One zero in each pair certifies
rejection. At the all-ones input, every one-coordinate observation also
fits a rejected word, so the arbitrary depth is exactly two. A tree can
realize these certificates by assigning one root branch per input.

In each pair the deterministic adversary answers one at the first distinct
coordinate and zero at the second, reusing replies on repeated queries.
Until both pairs are complete, there are compatible words with opposite
membership labels. The deterministic depth is therefore at least four,
and the full coordinate tree attains four.

## Falsifier

The binary language above is scattered-subword closed and satisfies
$h^{\mathrm{md}}_L(4)=4$ and $h^{\mathrm{ma}}_L(4)=2$.

## Evidence

The closed proposition
`D5/S3/Observer/Budget/HussainMembershipDepth.claim`
states the quantified equality. The settling theorem
`D5/S3/Observer/Budget/HussainMembershipDepth.result`
proves its literal negation. The two exact minima are used in its proof.
[Preregistered question and probe](https://github.com/the-omega-institute/trureturing/issues/38754)

## Triage

- **Proved in Lean.** The universal equality fails already over the binary
  alphabet at length four.
- **Proved in Lean.** The construction realizes both depths on the same
  full membership domain, with certificates for both labels.
- Equal-length subwords preserve any fixed-length set of generators on
  its own length slice. Thus scattered-subword closure alone allows every
  Boolean membership predicate on a fixed binary slice. The Lean result
  uses this argument for the four-coordinate predicate.
- The construction leaves the equality in the paper's specific examples
  intact. The exact gap for additional restrictions on the language and
  gaps at unbounded lengths for a single language remain open here.

## ASSUMED-UNVERIFIED

The paper and the surveyed sources delimit the literature check.
Coverage of all citing work and priority are unverified.
