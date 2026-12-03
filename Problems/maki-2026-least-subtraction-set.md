---
slug: maki-2026-least-subtraction-set
bibkey: maki2026extremal
doi: 10.48550/arXiv.2612.03786
url: https://arxiv.org/abs/2612.03786v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.result
---

# A least subtraction set violates Maki's proposed necessary condition

## Problem

Takuto Maki states Conjecture 4.2 in §4, p. 8.

> If S is minimum in S (W ), the following holds:
>
> (S − M ) ∩ W = {0}.

The board is \(X=\mathbb N_0^d\) for any positive integer \(d\). The family \(\mathcal S(W)\) consists of sets of nonzero moves whose normal-play P-positions are exactly \(W\). A minimum is a member contained in every member of the family. The set \(M=(W-W)^c\) is the complement in \(X\) of the legal differences of two P-positions. [Primary text](https://arxiv.org/pdf/2612.03786v1)

| Source clause | Lean |
| --- | --- |
| Arbitrary positive dimension and board | \(d>0\) and \(\texttt{Fin d → ℕ}\) |
| \(S\in\mathcal S(W)\) | \(\texttt{realizes W S}\) gives zero exclusion and the exact cover in Theorem 2.1 |
| \(S\) is minimum | \(\texttt{∀ U, realizes W U → S ⊆ U}\) |
| \(M=(W-W)^c\) | \(\texttt{allowed W}\) excludes vectors \(m\) for which \(a=b+m\) with \(a,b\in W\) |
| \((S-M)\cap W=\{0\}\) | Set equality with witnesses \(s=w+m\), \(s\in S\), \(m\in M\) |
| Refutation of the universally quantified conjecture | \(\texttt{result : ¬ claim}\) |

## Motivation

The conjecture is the converse of the sufficient condition in Theorem 3.1. Theorem 4.3 uses it to infer reflexivity from the existence of a least move set. [Primary text](https://arxiv.org/pdf/2612.03786v1)

## Gap

The scoped literature check covered the designated arXiv version, Maki's companion preprint on reflexivity and minimality, Larsson's work on invariant subtraction games, and exact repository matches. No prior refutation was found in that scope. [Preregistration #39019](https://github.com/the-omega-institute/trureturing/issues/39019)

## Route

Maki uses \(W=5\mathbb N_0+\{0,1\}\) in the example after Theorem 4.3 and infers, conditional on Conjecture 4.2, that no least move set exists. For this same \(W\), take \(S=\{2,3\}\). The shifts \(W+2\) and \(W+3\) have residues \(\{2,3\}\) and \(\{3,4\}\), respectively. Their union is exactly \(W^c\), so Theorem 2.1 gives \(P(S)=W\). The set of legal differences of P-positions has residues \(0,1,4\), with every natural number in those residues realized. Thus \(M=5\mathbb N_0+\{2,3\}\).

Every move set realizing \(W\) must permit a move from heap \(2\) into \(W\). The available P-targets are \(0,1\), and move \(1\) is forbidden because it joins two P-positions. Therefore move \(2\) is forced. At heap \(4\), the same two targets require move \(4\) or \(3\). Move \(4\) is forbidden because \(5=1+4\) joins two P-positions. Thus move \(3\) is forced, and \(S\) is least.

Since \(3\in S\) and \(2\in M\), the difference \(3-2=1\) lies in \((S-M)\cap W\). The sets \(S\), \(M\), and \(W\) are all nonempty.

## Falsifier

A single-heap least subtraction set suffices even though the conjecture quantifies over all positive dimensions. The decisive implication fails because a move may have a redundant use at one position and still be indispensable at a different position. At heap \(3\), move \(2\) also works. At heap \(4\), move \(3\) is indispensable.

## Evidence

The Lean result is [MakiLeastSubtractionRefutation.result](../D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.lean). It proves the exact cover at every heap size, leastness against arbitrary competing move sets, and the nonzero difference witness. [Source note](../Library/Computability/maki2026extremal.md)

## Triage

- **Refuted.** Conjecture 4.2 fails for Maki’s example. Theorem 3.1 proves the sufficient direction.
- **Direct consequence.** In the game whose moves are \(W\setminus\{0\}\), heap 2 is a P-position and heap 3 can move to it by subtracting 1. Therefore the dual of \(W\setminus\{0\}\) lacks move 3 and cannot realize \(W\), which requires that move. This verifies nonreflexivity of \(W\setminus\{0\}\) despite the existence of a least move set for \(W\), the opposite of the conclusion of Theorem 4.3 if its condition is dropped.
- **Open here.** Characterize least move sets directly from the non-P positions that force individual moves.

## ASSUMED-UNVERIFIED

Worldwide priority beyond the cited literature search is unverified.
