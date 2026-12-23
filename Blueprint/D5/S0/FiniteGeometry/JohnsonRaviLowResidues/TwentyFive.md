# Johnson–Ravi Problem 7.1 at residue distance twenty-five

## Abstract

The attained ordered triple maxima at residues 25 and 56 modulo 81.

**Theorem 1.1 (The attained natural maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive.greatest_ordered_triple_count_twenty_five_unconditional`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive.greatest_ordered_triple_count_twenty_five_unconditional` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let n, s and t be natural numbers with 27 ≤ s ≤ 81 and s, t ≤ 3ⁿ. Suppose t is congruent to 25 or 56 modulo 81. Among finite subsets A and B of (ℤ/3ℤ)ⁿ of sizes s and t, the greatest number of ordered triples (a, b, b′) with a ∈ A, b, b′ ∈ B and a + b = b′ is st − 25(s − 25).

If at most 27 shifts in A have loss below 25, the bound on 27 shifts controls their total. Otherwise four independent low-loss shifts determine a rank-four subspace. Majority rounding gives two sets of edits and is stable along every low-loss shift. The difference of the edit sizes is 25 in the ordinary case and 56 in the wrapped case. The ordinary estimate allows all low-loss directions. The edit mass budget limits the two possible size differences. When there is a wrapped shift outside the span, the ambient transverse theorem applies directly to the two edits in decreasing size order. The remaining wrapped case uses the horizontal estimate.

For n ≥ 4 and s ≥ 28, attainment uses the construction with full rank-four cosets and a partial coset, with complementation for residue 56. For n ≥ 4 and s = 27 it uses the 27-shift maximum. In dimension three feasibility forces s = 27 and t = 25, and every ordered pair in B determines exactly one shift in A.

**Theorem 1.2 (The attained signed maximum).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive.problem_7_1_twenty_five_unconditional`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive.problem_7_1_twenty_five_unconditional` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Under the same hypotheses, put r = t mod 81. In ℤ the greatest count is s(t − r) + r² − (81 − s) max(0, r − 27, 2r − 81). The last maximum is 0 when r = 25 and 31 when r = 56. For each residue the expression equals the integer cast of the attained natural maximum.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive.greatest_ordered_triple_count_twenty_five_unconditional`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive.problem_7_1_twenty_five_unconditional`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveStability](TwentyFiveStability.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrapped](TwentyFiveWrapped.md)
