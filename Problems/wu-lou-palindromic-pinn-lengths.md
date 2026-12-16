---
slug: wu-lou-palindromic-pinn-lengths
bibkey: wu2025pinn
doi: 10.3390/sym18010186
triage: theorem
motivation_gids:
  - D5/S1/Digit/Admissibility/WuLouPermutationInvariantNivenDigitSum
---

# Wu–Lou Question 6 on palindromic PINN lengths

## Problem

In Question 6 under **Open Problems and Future Research** in §9
(p. 13 of 14), Wu and Lou ask “What about palindromic PINNs?” This dossier
covers that palindrome clause. The §9 open-problems list in arXiv v3 ends at
Question 5.
[Journal version of record](https://doi.org/10.3390/sym18010186) · [arXiv v3](https://arxiv.org/abs/2508.01611v3)

For every natural \(k\), a palindromic decimal permutation-invariant Niven
number (PINN) of length \(k\) exists if and only if \(k\) is odd. A palindromic
decimal PINN of length \(k\) with at least two distinct digit values exists if
and only if \(k\) is odd and \(3\le k\).

## Motivation

The journal's Definition 1 is modeled by `DecimalPINN`. The original numeral is
positive with no leading zero. Its nonempty decimal digit list is stored
units-first, so the final list entry is nonzero. Its digit sum divides the
value `Nat.ofDigits 10 e` for every list permutation `e`. Leading zeros in a
permuted numeral contribute nothing to its value. Palindromicity is equality
with the reversal of the original list. The mixed condition allows a zero to
be one of the two distinct digit values. [Existing Lean model](../D5/S1/Digit/Admissibility/WuLouPermutationInvariantNivenDigitSum.lean)

## Gap

The journal already supplies the odd-length PINN witnesses by digit multiset.
Section 4.1 gives the single-digit PINNs, including \(1\). The permutations of
\(117\) in §5.2 include \(171\). The lists in §6.3 give the multiset of three
ones and \(k-3\) zeros for \(k=5,7,9\), and Theorem 1 gives the same multiset for
\(k\ge10\). At each odd \(k\ge5\) it can be arranged palindromically. Equation (1)
in §4.2 also implies odd length for repdigit PINNs, since the length must divide
the odd repunit. The Lean proof supplies the universal necessity, including
mixed PINNs and those with internal zeros, and combines it with the witnesses
to give the two exact equivalences. [Journal §§4.1–4.2, 5.2, 6.3, 7 and 8.5](https://doi.org/10.3390/sym18010186)

## Route

At even length, suppose \(m\) divides every digit of the original palindrome.
The mirrored pairs make the digit sum divisible by \(2m\). Put any chosen
digit in the units position, as in the proof of `coprime_sum_ten`. The
remaining positions contribute ten times a multiple of \(m\), which is
divisible by \(2m\). The permuted value is divisible by the digit sum, so
subtracting the contribution of the higher positions shows that the units
digit is divisible by \(2m\). Starting with \(m=1\) and applying the step
four times makes the nonzero leading digit a multiple of \(16\), contrary
to its being less than \(10\).
[Frozen predecessor](../D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.lean)

At length zero the list would be empty. At length one, \(1\) is a witness and
a singleton cannot contain two distinct digits. At length three, use \(171\)
with digit sum nine. At length \(2m+3\) for \(m\ge1\), use the string
\(1\,0^m\,1\,0^m\,1\), where \(0^m\) is a run of \(m\) zeros. It has digit sum
three and contains both zero and one. The first such witness is \(10101\) at
length five. In all three constructions the digit sum divides nine. Since
ten is congruent to one modulo that sum, every permutation is divisible by
the same sum.

## Falsifier

An even-length palindromic decimal PINN would refute necessity for the first
equivalence and, if mixed, for the second. An odd length with no palindromic
decimal PINN, or an odd length of at least three with no mixed witness, would
refute the corresponding sufficiency. A mixed witness at length one would
refute the lower bound.

## Evidence

`D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths.palindromic_pinn_lengths`
takes `k : Nat` and returns a conjunction of the two equivalences. Its first
projection quantifies over all palindromic witnesses. Its second also requires
`∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b`.
[Lean endpoint](../D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths.lean) · [Library source](../Library/Digit/wu2025pinn.md)

The typed Proved claim binds the palindrome clause to the single combined
theorem. [Frozen state](../Golden/Frozen/state/D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths.lean.json) · [Rendered theorem](../Blueprint/D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths.md)

## Triage

Tier 1. The proposed §3.2 judgment is `proof_shape: content` and
`admission_basis: open-problem-resolution`. The proof obligation is universal
odd-length necessity. The structural induction
`two_mul_dvd_sum_of_even_palindrome` doubles any common digit divisor in
the sum. The live helper `two_mul_dvd_digits_of_two_mul_dvd_sum` takes that
doubled sum divisor and divisibility of the original digits by the previous
divisor, and deduces divisibility of every original digit by the doubled
divisor. It adopts the units-position step from `coprime_sum_ten` in
`WuLouMixedZeroFreePINNLengths` and uses the previous divisor to control
the higher positions. The endpoint uses the resulting even-length
contradiction through `odd_of_palindrome` in both forward implications.
The journal's witnesses supply the existence directions.
[Preregistration #44632](https://github.com/the-omega-institute/trureturing/issues/44632)

## ASSUMED-UNVERIFIED

The source comparison covers the journal version and arXiv v3. Publication
priority for the universal even-length obstruction and exact odd-length
classifications remains unverified.
[Search scope in #44632](https://github.com/the-omega-institute/trureturing/issues/44632)
