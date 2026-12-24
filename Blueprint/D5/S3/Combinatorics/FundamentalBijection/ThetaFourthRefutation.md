# A Counterexample to the Fourth-Iterate Generating Function

## Abstract

The proposed fourth-iterate generating function for 231 fails in degree six.

**Theorem 1.1 (Refutation of the fourth-iterate formula).**

Lean statement: `D5/S3/Combinatorics/FundamentalBijection/ThetaFourthRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FundamentalBijection/ThetaFourthRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/archer-laudone-conjecture-5-6-k4` (refuted) by `D5/S3/Combinatorics/FundamentalBijection/ThetaFourthRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"archer-laudone-conjecture-5-6-k4","declaration_gid":"D5/S3/Combinatorics/FundamentalBijection/ThetaFourthRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Robert P. Laudone (2024). *Pattern avoidance and the fundamental bijection*. DOI: [10.48550/arXiv.2407.06338](https://doi.org/10.48550/arXiv.2407.06338). URL: <https://arxiv.org/abs/2407.06338v1>.

*Commentary.*

The degree-six coefficient for 231 counts 25 permutations of size six that avoid 231 and are fixed by the fourth iterate of the fundamental bijection. Comparing coefficients through degree six in the proposed power series identity requires 26. This refutes the formula asserted jointly for 231 and 312 in Conjecture 5.6 for k = 4.

## References

- Truth anchor: `D5/S3/Combinatorics/FundamentalBijection/ThetaFourthRefutation.result`
- Dependency: [D5/S3/Combinatorics/FundamentalBijection/ThetaFixedDefs](ThetaFixedDefs.md)
