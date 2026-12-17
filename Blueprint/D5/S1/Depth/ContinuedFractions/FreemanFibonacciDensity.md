# Freeman’s Fibonacci Palindromic Density

## Abstract

Freeman’s block-coded Fibonacci word has m-palindromic density equal to the reciprocal golden ratio.

**Theorem 1.1 (The Fibonacci equality in Conjecture 7.1).**

Lean statement: `D5/S1/Depth/ContinuedFractions/FreemanFibonacciDensity.goldenDigit_density`

*Proof.* Machine-checked in Lean as `D5/S1/Depth/ContinuedFractions/FreemanFibonacciDensity.goldenDigit_density` (`✓ std3`). ∎

*Resolves.* `Problems/freeman-fibonacci-palindromic-density` (proved) by `D5/S1/Depth/ContinuedFractions/FreemanFibonacciDensity.goldenDigit_density`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"freeman-fibonacci-palindromic-density","declaration_gid":"D5/S1/Depth/ContinuedFractions/FreemanFibonacciDensity.goldenDigit_density","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* David M. Freeman (2017). *Generalized Palindromic Continued Fractions*. DOI: [10.1216/RMJ-2018-48-1-219](https://doi.org/10.1216/RMJ-2018-48-1-219). URL: <https://arxiv.org/abs/1604.06755v2>.

*Commentary.*

For positive integers m, r and s with r ≠ s, replace the two letters of the Fibonacci word beginning a,b,a,a,b by (mr,r) and (ms,s), respectively. The resulting sequence is Freeman’s F(m,r,s). The density uses the upper limsup of the ratios of consecutive positive qualifying lengths in their complete increasing enumeration. The reciprocal golden ratio is 1/φ, where φ = (1+√5)/2.

The finite continued-fraction matrix criterion is q = m·u for off-diagonal entries q and u. Weighted transposition reverses the order of the two-digit blocks while preserving each block matrix. Matrix injectivity and r ≠ s therefore identify the even qualifying prefixes with palindromic prefixes of the underlying Fibonacci word. The frozen theorem goldenWord_palindromic_prefix_iff gives their positive block lengths Fib(Q+2) − 2 for Q ≥ 2.

For m > 1, an odd prefix has upper-right entry 1 modulo m, which rules out q = m·u. For m = 1, the letters are doubled. In an odd palindrome of length at least three, the last complete doubled pair reflects to positions 1 and 2 in zero-based indexing. Those digits are r and s, which are distinct. The singleton qualifies.

Index the even lengths by j ≥ 0, starting at 2. The exact ratio of consecutive even lengths is

$$
\frac{2(\operatorname{Fib}(j+4)-2)}{2(\operatorname{Fib}(j+5)-2)}=\frac{\operatorname{Fib}(j+4)-2}{\operatorname{Fib}(j+5)-2}
$$

This ratio converges to 1/φ. When m = 1, the initial length 1 adds the single ratio 1/2 before the even-length ratios. Thus the full ratio sequence converges to 1/φ in both cases, giving the upper limsup.

## References

- Truth anchor: `D5/S1/Depth/ContinuedFractions/FreemanFibonacciDensity.goldenDigit_density`
- Dependency: [D5/S1/Depth/ContinuedFractions/FreemanPalindromicDensityRefutation](FreemanPalindromicDensityRefutation.md)
