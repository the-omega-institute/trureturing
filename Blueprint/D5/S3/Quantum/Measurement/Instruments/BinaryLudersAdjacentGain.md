# Adjacent inverse count columns

## Abstract

Adjacent count outcomes attain the sharp inverse gain for a strictly ordered binary Lüders spectrum.

**Theorem 1.1 (Adjacent-pair formula for inverse gain).**

$$A=\frac{1}{2} \operatorname{max}_{0\le k< n}(\left\lVert C_{.,k} \right\rVert_{1}+\left\lVert C_{.,k+1} \right\rVert_{1})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/BinaryLudersAdjacentGain.inverse_gain_eq_adjacent_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n + 1 strictly ordered spectral values in [0, 1] and n ≥ 1, let C be the inverse count matrix. The gain equals one half of the largest sum of the ℓ¹ norms of two successive inverse columns. The adjacent counts are k and k + 1 for every k from zero through n − 1.

The weighted omitted-factor sum has one interlacing root in each spectral gap in the original variable. Those roots lie strictly inside the unit interval even when the spectrum contains zero and one. Their transformed roots give a positive affine-factor product. The binomially normalized coefficients are the inverse column norms and form a positive log-concave sequence.

An adjacent norm sum dominates the sum for any two distinct counts. The products of corresponding entries in adjacent columns are nonpositive. This makes the total variation between adjacent inverse columns exactly half their norm sum. Substitution in inverse_gain_and_modulus gives the same sharp population bound and attainable error-budget modulus with the adjacent formula.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/BinaryLudersAdjacentGain.inverse_gain_eq_adjacent_max`
- Dependency: [D5/S3/Quantum/Measurement/Instruments/BinaryLudersInverseCoefficients](BinaryLudersInverseCoefficients.md)
