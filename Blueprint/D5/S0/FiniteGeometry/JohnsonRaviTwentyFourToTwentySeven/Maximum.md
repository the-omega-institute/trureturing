# Johnson–Ravi Problem 7.1 for twenty-four through twenty-seven shifts

## Abstract

The exact ordered triple maximum at 24 through 27 shifts.

**Theorem 1.1 (The maximum under the published hypotheses).**

$$\forall n,s,t,m,r: \mathbb{N}, 24 \leq s \leq 27 \land s < \frac{3^{n}}{3} \land 0 < t < 3^{n} \land \operatorname{mod}\left(t, 27\right) \neq 0 \land t = 27m + r \land 0 < r < 27 \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = s \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, s(t - r) + r^2 - (27 - s)\operatorname{max}\left(0, \operatorname{max}\left(r - 9, 2r - 27\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.problem_7_1_24_to_27` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

CountTriples counts ordered triples (a,b,b′) in A × B × B with a+b=b′. The paper takes N=3^n and h to be the least power of three at least s. For each of the four shift counts h=27, and the stated quotient and remainder are the Euclidean division of t by 27. IsGreatest asserts attainment and bounds every admissible pair of sets.

**Theorem 1.2 (The maximum at every residue in dimension at least four).**

$$\forall n,s,t,r: \mathbb{N}, 4 \leq n \land 24 \leq s \leq 27 \land t < 3^{n} \land r = \operatorname{mod}\left(t, 27\right) \implies \operatorname{IsGreatest}\left(\{z \mid \exists A: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \exists B: \operatorname{Finset}\left(\mathbb{F}_{3}^{n}\right), \operatorname{card}\left(A\right) = s \land \operatorname{card}\left(B\right) = t \land \operatorname{CountTriples}\left(A, B\right) = z\}, s(t - r) + r^2 - (27 - s)\operatorname{max}\left(0, \operatorname{max}\left(r - 9, 2r - 27\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.result_24_to_27_all_residues` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Use the upper bounds at 23, 25 and 27 shifts. For a fixed B, overlaps of opposite shifts agree. The best even score is the midpoint between its adjacent odd scores, and the proposed maxima have the same midpoint identity. The odd bounds therefore imply the 24- and 26-shift bounds.

For each s, take the first s cube shifts in base-three order. Fill whole cube cosets and an initial segment of r sites in a further coset. Every full coset contributes 27s. In the last coset, each of the 27−s omitted shifts contributes max(0,r−9,2r−27) to the full r² overlap sum. At residue zero the formula gives st, including t=0.

**Theorem 1.3 (The least admissible power of three is 27).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.least_power_of_three`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.least_power_of_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

The preceding power is nine, below every s in this range.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.least_power_of_three`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.problem_7_1_24_to_27`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum.result_24_to_27_all_residues`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds](OddUpperBounds.md)
