# Dyadic localization of the Weil prime term

## Abstract

Five narrow source cells confine the logarithmic prime samples to four dyadic shifts.

**Theorem 1.1 (An explicit logarithmic gap).**

$$\forall a \in Nat, b \in Nat,\; (0 < a \land a < b) \Rightarrow \frac{1}{a + 1} \le \operatorname{log}\left(b\right) - \operatorname{log}\left(a\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Separator/SparsePrimeLocalization.log_nat_step_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive integers a<b, log b-log a is at least 1/(a+1). Apply log x≥1-1/x at x=(a+1)/a, then use monotonicity of log. This separates unequal integer logarithms when a correlation peak is confined to a sufficiently narrow interval.

**Definition 1.2 (Five source cells).**

$$\forall e \in Real,\; \operatorname{fiveClusterSupport}\left(e\right) = \operatorname{Icc}\left(-2 \cdot \operatorname{log}\left(2\right) - e, -2 \cdot \operatorname{log}\left(2\right) + e\right) \cup \operatorname{Icc}\left(-\operatorname{log}\left(2\right) - e, -\operatorname{log}\left(2\right) + e\right) \cup \operatorname{Icc}\left(0 - e, 0 + e\right) \cup \operatorname{Icc}\left(\operatorname{log}\left(2\right) - e, \operatorname{log}\left(2\right) + e\right) \cup \operatorname{Icc}\left(2 \cdot \operatorname{log}\left(2\right) - e, 2 \cdot \operatorname{log}\left(2\right) + e\right)$$

*Formalization.* `D5/S3/Weil/Separator/SparsePrimeLocalization.fiveClusterSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cells have half-width e and centers at minus two, minus one, zero, one and two times log 2. The definition also includes nonpositive half-widths.

**Theorem 1.3 (The full prime term equals its four dyadic contributions).**

$$\forall f \in WeilTestFunction, e \in Real,\; (e < \frac{1}{34} \land \operatorname{tsupport}\left(f\right) \subseteq \operatorname{fiveClusterSupport}\left(e\right)) \Rightarrow \operatorname{primeTerm}\left(\operatorname{convolutionSquare}\left(f\right)\right) = \sum_{n \in \{2, 4, 8, 16\}} \operatorname{primeSummand}\left(\operatorname{convolutionSquare}\left(f\right), n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Separator/SparsePrimeLocalization.primeTerm_eq_four_dyadic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two nonzero source values in the correlation integral force their logarithmic separation to lie within 2e of k log 2 for an integer k between minus four and four. At a positive integer logarithm the index k must be positive. For m at most sixteen, distinct positive integers have logarithms separated from log m by at least 1/17. This follows from the lower bound log x at least 1 minus the reciprocal of x and monotonicity.

Since 2e is below 1/17, every surviving integer equals a power of two with exponent from one to four. All other correlation integrands vanish pointwise; the von Mangoldt factor removes zero and one. Thus the original infinite prime term equals the stated finite sum, with the original complex correlations and weights. Gamma and pole terms are unaffected. The identity alone does not assert positivity of the Weil form.

## References

- Truth anchor: `D5/S3/Weil/Separator/SparsePrimeLocalization.fiveClusterSupport`
- Truth anchor: `D5/S3/Weil/Separator/SparsePrimeLocalization.log_nat_step_lower`
- Truth anchor: `D5/S3/Weil/Separator/SparsePrimeLocalization.primeTerm_eq_four_dyadic`
