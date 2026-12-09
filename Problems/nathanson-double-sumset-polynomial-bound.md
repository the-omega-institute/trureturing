---
slug: nathanson-double-sumset-polynomial-bound
bibkey: nathanson2025sumsets
doi: 10.1007/s10474-025-01559-7
url: https://arxiv.org/abs/2411.02365v5
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/NathansonDoubleSumsetPolynomialBound.result
---

# Polynomial bounds for Nathanson's double-sumset realizations

## Problem

Problem 1 in the later paper asks for a polynomial coordinate bound for ordinary and restricted double-sumset realizations, as posed separately in the earlier Problems 6 and 7. The restricted equality in both versions is read as $|\widehat{2A}|=t$ from the surrounding cardinality question. Ordinary sums allow repeated summands and restricted sums require distinct summands. [Later Problem 1, §4, p. 4](https://arxiv.org/pdf/2603.15556v4#page=4) · [Earlier Problems 6 and 7, §4, p. 11](https://arxiv.org/pdf/2411.02365v5#page=11)

The proposed public result is the conjunction of these two propositions, in order.

```lean
(∀ k t : ℕ, 1 ≤ k → 2 * k - 1 ≤ t → t ≤ (k + 1).choose 2 →
  ∃ A : Finset ℕ, A.card = k ∧ A ⊆ Finset.Icc 0 (32 * k ^ 4) ∧
    (A + A).card = t) ∧
(∀ k t : ℕ, 2 ≤ k → 2 * k - 3 ≤ t → t ≤ k.choose 2 →
  ∃ A : Finset ℕ, A.card = k ∧ A ⊆ Finset.Icc 0 (32 * k ^ 4) ∧
    (NathansonP7.restrictedDoubleSums A).card = t)
```

## Motivation

The proposed settling GID is `D5/S3/Arith/Additive/NathansonDoubleSumsetPolynomialBound.result`, with admission as an open-problem resolution under #42067. The proposed primary bibliography note uses `nathanson2025sumsets` and Scribe reference `D5/L/ArithUnits/nathanson2025sumsets`. [Issue #42067](https://github.com/the-omega-institute/trureturing/issues/42067) · [Primary journal article](https://doi.org/10.1007/s10474-025-01559-7)

## Gap

The earlier ordinary realization bound allows coordinates up to $2^k-1$. The induction already gives a list in time polynomial in $k$ by appending $2\max(B)+1$. The coordinate-bound question asks for polynomial magnitude in $k$. The ordinary exponential bound appears as $N(2,k)\le 2^k$ with witnesses in $[0,N-1]$ in *Compression and Complexity*, §1, p. 3. [Primary Theorem 5](https://arxiv.org/pdf/2411.02365v5#page=9) · [Compression and Complexity](https://arxiv.org/pdf/2505.20998v2#page=3)

## Route

Subtract $t$ from the relevant unordered pair count. For the core $B=[0,m-1]\cup\{b\}$ with $b=m-1+d$, ordinary sums give $[0,b+m-1]\cup\{2b\}$ for $1\le d\le m$, with deficit $\binom m2+1-d$. Restricted sums give $[1,b+m-1]$ for $m\ge2$ and $1\le d\le m-1$, with deficit $\binom{m-1}2+1-d$. The respective deficit intervals $[\binom{m-1}2,\binom m2]$ and $[\binom{m-2}2,\binom{m-1}2]$ meet at consecutive endpoints. Taking $m\le k-1$ covers the required deficits. The ordinary $k=1$ and restricted $k=2$ cases use $\{0\}$ and $\{0,1\}$, respectively.

Add $k-|B|$ padding entries $16k^4+(2k+1)((2k^2+1)i+i^2)$, starting at $i=0$. The core lies in $[0,2k]$ and the padding in $[16k^4,22k^4)$. The three sum ranges are contained in $[0,4k]$, $[16k^4,24k^4)$, and $[32k^4,\infty)$, respectively. Padding spacing exceeds the core diameter, so a mixed sum identifies both entries. For two padding entries, quotient and remainder after removing the offset and scale recover $i+j$ and $i^2+j^2$, since $i^2+j^2<2k^2+1$. These determine $ij$ and the unordered pair. Every added admissible pair contributes a new sum and preserves the deficit.

## Falsifier

Any admissible $(k,t)$ for which the constructed set has the wrong size, lies outside $[0,32k^4]$, or has the wrong sumset cardinality would falsify the constructor specification. In particular, a collision involving padding between different admissible unordered pairs would falsify the deficit-preservation argument. A failure of the construction alone would leave open whether another witness fits the same bound.

## Evidence

The supplied Lean fragment gives `ordinary_endpoint` and `restricted_endpoint` with explicit witnesses `ordinaryWitness k t` and `restrictedWitness k t`. The proposed combined statement certifies set sizes, the coordinate bound, and exact sumset counts. The supplied audit reports no counterexample among 841 cores, 4,090 ordinary targets, and 3,683 restricted targets through $k=30$. The audit also identifies an incorrect intermediate maximum in the primary Theorem 6. For $B=\{0,1,2,4\}$ the maximum restricted sum is $6$, whereas $2\max(B)-1=7$. Using $2\max(B)$ for the new element still separates the old and new sums in that induction. [Primary Theorem 6](https://arxiv.org/pdf/2411.02365v5#page=10)

## Triage

The proposed theorem gives an affirmative quartic bound for both variants. For valid binary input $(k,t)$ of length $L=\Theta(\log(k+1))$, a descriptor stores the core parameters and padding count in $O(L)$ bits. Binary search for $m$ takes $O(L)$ comparisons using $O(L^2)$-bit-operation arithmetic per comparison. Recovering $d$ by subtraction completes the descriptor in $O(L^3)$ bit operations. The constant second difference $2(2k+1)$ of the padding permits sorted list emission in $O(L^3+kL)$ bit operations. Any explicit binary list of $k$ distinct nonnegative integers requires $\Omega(kL)$ bits, since at least half the entries are at least $\lfloor k/2\rfloor$. Explicit output therefore takes exponential time in the binary input length. The bit-cost analysis is a prose deduction from the construction.

## ASSUMED-UNVERIFIED

The bounded literature screen leaves priority and exhaustive absence of prior solutions unverified. Compilation, axiom closure, and freeze of the combined declaration are unverified for this scratch packet.
