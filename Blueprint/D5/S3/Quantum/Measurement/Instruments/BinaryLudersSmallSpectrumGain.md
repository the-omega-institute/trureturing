# Small known spectra

## Abstract

The sharp total-variation modulus for the binary Lüders count law has closed forms for two and three spectral values.

**Theorem 1.1 (Two spectral values).**

Lean statement: `D5/S3/Quantum/Measurement/Instruments/BinaryLudersSmallSpectrumGain.two_value_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/BinaryLudersSmallSpectrumGain.two_value_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For ordered nodes a < b, one binary observation is sufficient. The two inverse columns differ by opposite entries of magnitude 1/(b − a), so the gain is 1/(b − a). The distance-one witnesses are the two pure spectral populations.

**Theorem 1.2 (Three spectral values).**

Lean statement: `D5/S3/Quantum/Measurement/Instruments/BinaryLudersSmallSpectrumGain.three_value_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/BinaryLudersSmallSpectrumGain.three_value_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ a < b < c ≤ 1, set x = b − a and y = c − b. At length two the inverse column distances for counts (0, 1) and (1, 2) are (a+c)/(2xy) and (2−a−c)/(2xy), respectively. The distance for (0, 2) is bounded by their maximum, so the gain equals (1 + |a+c−1|)/(2xy). The end values zero and one are allowed.

The three inverse rows come from the quadratic Lagrange cardinal polynomials in the Bernstein basis. The adjacent columns have opposite signs in each row. The estimate for the nonadjacent pair follows by comparing its triangle bound with the larger adjacent distance. [Allen and Kirby, §2.2](https://arxiv.org/abs/2005.03251)

At fixed distinct relative offsets, moving the nodes to a common limit with scale h makes the two-value gain proportional to h⁻¹ and the three-value gain of order h⁻². The three-value numerator lies between one and two throughout the closed interval.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/BinaryLudersSmallSpectrumGain.three_value_gain`
- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/BinaryLudersSmallSpectrumGain.two_value_gain`
- Dependency: [D5/S3/Quantum/Measurement/Instruments/BinaryLudersCountRecovery](BinaryLudersCountRecovery.md)
