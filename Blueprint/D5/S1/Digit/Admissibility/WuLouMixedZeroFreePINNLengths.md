# Lengths of Mixed Zero-Free PINNs

## Abstract

The lengths of mixed zero-free decimal PINNs from ten digits onward.

In Section 9, Open Problems and Future Research, Question 4 (p. 13) of Huiling Wu and Senyue Lou's Permutation-Invariant Niven Numbers (Symmetry 18(1), 186, 2026), the authors ask, "Can we find PINNs without zeros for k ≥ 10?" The end of Section 6.3 (p. 9) sets aside repdigit PINNs when reporting that no zero-free examples of these lengths had been found. The theorem classifies the lengths in this non-repdigit case. They are 12, 15, 18, 21, 24, and 42.

**Theorem 1.1 (Exact length spectrum).**

$$\forall k \in \mathbb{N},\; 10\le k\implies((\exists d \in DecimalPINN,\; length\left(digits\left(d\right)\right)=k\land (\forall a \in digits\left(d\right),\; 0<a)\land (\exists a \in digits\left(d\right),\; \exists b \in digits\left(d\right),\; a\neq b))\iff k\in \{12,15,18,21,24,42\})$$

*Proof.* Machine-checked in Lean as `D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.result` (`✓ std3`). ∎

*Resolves.* `Problems/wu-lou-mixed-zero-free-pinn-lengths` (proved) by `D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"wu-lou-mixed-zero-free-pinn-lengths","declaration_gid":"D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Huiling Wu, Senyue Lou (2026). *Permutation-Invariant Niven Numbers*. DOI: [10.3390/sym18010186](https://doi.org/10.3390/sym18010186). URL: <https://arxiv.org/abs/2508.01611>.

*Commentary.*

A DecimalPINN has a decimal digit list whose sum divides the value of every permutation. Here all digits are positive and at least two digit values occur.

For necessity, divide the digits by their greatest common divisor. The swap divisibility and coprimality with ten restrict the normalized digit sum to 21, 27, or 63. For sum 27 the length is a multiple of three strictly below 27. For sums 21 and 63 the length is a multiple of 42 and at most the digit sum.

For sufficiency, digits 1 and 4 with sum 27 give the first five lengths. Thirty-nine copies of 1 and three copies of 8 give length 42. The divisibility checks apply to every permutation of each witness.

## References

- Truth anchor: `D5/S1/Digit/Admissibility/WuLouMixedZeroFreePINNLengths.result`
- Dependency: [D5/S1/Digit/Admissibility/WuLouPermutationInvariantNivenDigitSum](WuLouPermutationInvariantNivenDigitSum.md)
