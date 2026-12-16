# Lengths of Palindromic PINNs

## Abstract

The exact lengths of palindromic decimal PINNs, including those with distinct digits.

Question 6 under Open Problems and Future Research in §9 (p. 13) of the cited journal article asks, "What about palindromic PINNs?" The theorem answers that clause by classifying the lengths of all palindromic PINNs and of those with at least two distinct digits.

**Theorem 1.1 (Exact length classification).**

$$\forall k \in \mathbb{N},\; (((\exists d \in DecimalPINN,\; length\left(digits\left(d\right)\right) = k \land Palindrome\left(digits\left(d\right)\right)) \Leftrightarrow Odd\left(k\right)) \land ((\exists d \in DecimalPINN,\; length\left(digits\left(d\right)\right) = k \land \left(Palindrome\left(digits\left(d\right)\right) \land (\exists a \in digits\left(d\right),\; \exists b \in digits\left(d\right),\; a \ne b)\right)) \Leftrightarrow (Odd\left(k\right) \land 3 \le k)))$$

*Proof.* Machine-checked in Lean as `D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths.palindromic_pinn_lengths` (`✓ std3`). ∎

*Resolves.* `Problems/wu-lou-palindromic-pinn-lengths` (proved) by `D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths.palindromic_pinn_lengths`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wu-lou-palindromic-pinn-lengths","declaration_gid":"D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths.palindromic_pinn_lengths","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Huiling Wu, Senyue Lou (2026). *Permutation-Invariant Niven Numbers*. DOI: [10.3390/sym18010186](https://doi.org/10.3390/sym18010186). URL: <https://arxiv.org/abs/2508.01611>.

*Commentary.*

A DecimalPINN has a nonempty decimal digit list with a nonzero most significant digit. Its digit sum divides the base-ten value of every permutation, including those with leading zeros. A palindrome reads the same in either direction. The mixed case requires two distinct digit values and allows zeros.

The journal already supplies the digit multisets for all odd lengths. Section 4.1 includes 1, Section 5.2 lists 117 whose permutations include 171, and Section 6.3 and Theorem 1 supply the three-ones multisets for the larger odd lengths. At length zero there is no witness. At length one there is a palindrome but no mixed one. At length three use 171, of digit sum nine. At each odd length from five onward, put a 1 at each end and at the center, with zeros in the two equal nonempty runs. The sum is three. In each construction the sum divides nine, so it divides every permuted value by the decimal digit-sum congruence.

The necessity proof excludes every positive even length. If a natural number m divides every original digit, the mirrored pairs make the digit sum divisible by 2m. For each digit, use the units-position argument from the coprime_sum_ten proof in WuLouMixedZeroFreePINNLengths. With the chosen digit in the units position, the higher positions contribute ten times a multiple of m, hence a multiple of 2m. The digit sum divides the permuted value, so 2m divides that value too. Subtracting the contribution from the higher positions shows that 2m divides the chosen digit. Starting at m = 1 and doubling four times gives a nonzero leading digit divisible by sixteen, impossible for a decimal digit.

## References

- Truth anchor: `D5/S1/Digit/Admissibility/WuLouPalindromicPINNLengths.palindromic_pinn_lengths`
- Dependency: [D5/S1/Digit/Admissibility/WuLouPermutationInvariantNivenDigitSum](WuLouPermutationInvariantNivenDigitSum.md)
