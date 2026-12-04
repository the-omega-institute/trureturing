# Johnson–Ravi Problem 7.1 at residue distance twenty-six

## Abstract

Attained ordered triple maxima at residues 26 and 55 modulo 81.

On this residue slice, the published Problem 7.1 domain requires s < 3^(n − 1) and 0 < t < 3ⁿ. The size condition implies s ≤ 3ⁿ, and the residues force t > 0. The stated range also includes n = 4, s = 28, t = 26, where both formulas give the attained maximum 676. This example lies in the range of Johnson–Ravi Theorem 4.2.

**Theorem 1.1 (The attained natural maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.greatest_distance26`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.greatest_distance26` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let n, s and t be natural numbers with 28 ≤ s ≤ 81, s ≤ 3ⁿ, and t < 3ⁿ. Put r = t mod 81 and suppose r = 26 or r = 55. For finite subsets A and B of (ℤ/3ℤ)ⁿ of sizes s and t, count the ordered triples (a, b, b′) ∈ A × B × B satisfying a + b = b′. The greatest attainable count in ℕ is st − 26(s − 26), with natural-number subtraction.

The upper bound applies a loss inequality to low-loss shifts via majority rounding along four independent shifts of minimum total loss. The two rounding edits have size difference 26 or 55. The ordinary, horizontal wrapped, and transverse wrapped cases give the required bound. The score-reduction theorem then gives the attained maximum.

**Theorem 1.2 (The attained signed maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.problem_7_1_distance26`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.problem_7_1_distance26` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let n, s and t be natural numbers with 28 ≤ s ≤ 81, s ≤ 3ⁿ, and t < 3ⁿ. Put r = t mod 81 and suppose r = 26 or r = 55. For finite subsets A and B of (ℤ/3ℤ)ⁿ of sizes s and t, count the ordered triples (a, b, b′) ∈ A × B × B satisfying a + b = b′. With counts viewed in ℤ, the greatest is s(t − r) + r² − (81 − s) max(0, max(r − 27, 2r − 81)). The inner correction maximum is 0 for r = 26 and 29 for r = 55. This is the signed expression of the attained maximum for the two stated residues.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.greatest_distance26`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix.problem_7_1_distance26`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixLoss](TwentySixLoss.md)
