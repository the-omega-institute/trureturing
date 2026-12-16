---
slug: wu-lou-mixed-zero-free-pinn-lengths
bibkey: wu2025pinn
doi: 10.3390/sym18010186
url: https://arxiv.org/abs/2508.01611
triage: theorem
motivation_gids:
  - D5/S1/Digit/Admissibility/WuLouPermutationInvariantNivenDigitSum
---

# Wu–Lou Question 4 on mixed zero-free PINN lengths

## Problem

Huiling Wu and Senyue Lou ask in §9, **Open Problems and Future Research**,
Question 4, p. 13 of 14, “Can we find PINNs without zeros for k ≥ 10?”
At the end of §6.3, p. 9 of 14, they report that, apart from repdigit PINNs,
no zero-free PINNs of length at least ten had been found. The exact
classification here concerns that non-repdigit case. The authors' separate
question about faster generation algorithms is outside its scope.
[Huiling Wu and Senyue Lou, *Permutation-Invariant Niven Numbers*, Symmetry 18(1), 186 (2026)](https://doi.org/10.3390/sym18010186)

A positive decimal integer is permutation-invariant Niven if its digit sum
divides the value of every permutation of its digits. For every natural
\(k\ge10\), a zero-free decimal PINN with at least two distinct digit values
exists if and only if \(k\in\{12,15,18,21,24,42\}\).

## Motivation

The frozen `DecimalPINN` structure already describes permutation invariance for
decimal digit lists. Zero-freeness makes every permutation a numeral of length
\(k\). The distinct-digit condition selects the mixed case. [Existing Lean model](../D5/S1/Digit/Admissibility/WuLouPermutationInvariantNivenDigitSum.lean)

## Gap

The six witnesses give an affirmative existence answer in the non-repdigit
case. The classification also rules out every other length from ten onward
in that case. Repdigit PINNs are treated separately in §4.2 of the paper.

## Route

Divide all digits by their greatest common divisor. This preserves length,
positivity, distinctness, and permutation divisibility. Swapping two digits
forces the normalized sum to divide nine times their difference. Coprimality
with ten and the bounds on that difference reduce the possible normalized sums
to 21, 27, and 63.

For sum 27, the digits share a nonzero residue modulo three, so the length is
a multiple of three. Mixed positive digits have sum strictly larger than their
length. For sums 21 and 63, the digits share a nonzero residue modulo seven.
The length is divisible by seven, and divisibility of the decimal value gives
divisibility of the length by the order of 10 modulo seven, which is six.
Thus the length is a multiple of 42 and at most the normalized digit sum.

For \(k=12,15,18,21,24\), use \((27-k)/3\) copies of 4 and fill the remaining
positions with 1. Every permutation has digit sum 27 and decimal value
congruent to \(27+9\binom{k}{2}\) modulo 27, which is zero at these lengths.
For \(k=42\), use 39 copies of 1 and three copies of 8. Every permutation
has digit sum 63. Its value is divisible by nine by the digit-sum congruence,
and by seven because both digits are congruent to 1 modulo seven and the
length consists of seven blocks of length six.

## Falsifier

A mixed zero-free decimal PINN of length at least ten outside the six listed
lengths would refute necessity. A listed length at which no such PINN exists
would refute sufficiency.

## Evidence

`D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.result` proves both
directions for every natural \(k\ge10\). It uses the existing `DecimalPINN`
structure, whose `permutation_divisibility` field quantifies over every
`List.Perm` and uses base-ten `Nat.ofDigits`.
[Lean endpoint](../D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.lean)
· [Library source](../Library/Digit/wu2025pinn.md)

The typed Proved resolution has one member, the length classification above.
[Frozen state](../Golden/Frozen/state/D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.lean.json)
· [Rendered theorem](../Blueprint/D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.md)

## Triage

Tier 1. The proof shows that the primitive digit sum controls the possible
lengths. In particular, the order of ten modulo seven forces the length-42
case for primitive sums divisible by seven. The restriction \(k\ge10\)
complements the paper's search through nine digits. The classification
leaves repdigits and the efficiency of generation algorithms as separate
questions. [Preregistration #44623](https://github.com/the-omega-institute/trureturing/issues/44623)

## ASSUMED-UNVERIFIED

The preregistration reports searches by title, DOI, question wording and
proposed length set. Its checked results include related work on repdigits
and the repository's earlier digit-sum result. It reports no matching
non-repdigit length classification. Independent publication priority remains
unverified. [Search scope in #44623](https://github.com/the-omega-institute/trureturing/issues/44623)
· [Related repdigit article](https://www.mdpi.com/2073-8994/18/10/1726)
· [Earlier digit-sum issue #8342](https://github.com/the-omega-institute/trureturing/issues/8342)
