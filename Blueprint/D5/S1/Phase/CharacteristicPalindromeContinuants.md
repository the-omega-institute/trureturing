# Characteristic Palindrome Continuants

## Abstract

Growth, approximation, and coprimality for the computed continued-fraction convergents.

**Definition 1.1 (Computed convergent denominator).**

$$\forall(\alpha:\mathbb{R})(k:\mathbb{N}),\operatorname{convergentDenominator}(\alpha,k)=\operatorname{Nat}.\operatorname{floor}([\operatorname{GenContFract}.\operatorname{of}(\alpha)].\operatorname{dens}(k))$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeContinuants.convergentDenominator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural-valued floor is applied to the Mathlib denominator.

**Definition 1.2 (Computed convergent numerator).**

$$\forall(\alpha:\mathbb{R})(k:\mathbb{N}),\operatorname{convergentNumerator}(\alpha,k)=\operatorname{Int}.\operatorname{floor}([\operatorname{GenContFract}.\operatorname{of}(\alpha)].\operatorname{nums}(k))$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeContinuants.convergentNumerator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer-valued floor is applied to the Mathlib numerator.

**Definition 1.3 (Bounded positive-index partial quotients).**

$$\forall(\alpha:\mathbb{R})(B:\mathbb{N}),\operatorname{BoundedPartialQuotients}(\alpha,B)\iff[\forall(k:\mathbb{N}),\exists(a:\mathbb{N}),1\leq a\land a\leq B\land[\operatorname{GenContFract}.\operatorname{of}(\alpha)].s_{k}=\operatorname{some}(\langle1,a\rangle)]$$

*Formalization.* `D5/S1/Phase/CharacteristicPalindromeContinuants.BoundedPartialQuotients` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subscript on s denotes optional lookup (s.get? k). Stream index k stores the pair with numerator one and denominator a at continued-fraction position k + 1.

**Theorem 1.4 (Convergent Bézout identity).**

$$\forall(\alpha:\mathbb{R})(k:\mathbb{N}),\operatorname{Irrational}(\alpha)\longrightarrow\exists(u v:\mathbb{Z}),u[-\operatorname{convergentNumerator}(\alpha,k)]+v\operatorname{convergentDenominator}(\alpha,k)=1$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeContinuants.pinned_convergent_bezout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The adjacent determinant supplies integer coefficients. The sign on the numerator matches the rotation-grid argument.

**Theorem 1.5 (Convergent bounds for the score).**

$$\forall(\alpha:\mathbb{R}),\operatorname{Irrational}(\alpha)\longrightarrow\operatorname{ConvergentBounds}(\alpha,\operatorname{convergentNumerator}(\alpha),\operatorname{convergentDenominator}(\alpha))$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeContinuants.pinned_convergent_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Irrationality keeps the continued-fraction stream from terminating. The integral continuant recurrence gives a denominator of one at index zero, monotonicity, two-step doubling, and a denominator of at least thirteen at index six. The adjacent continuant determinant and the signed convergent errors give both approximation bounds.

**Theorem 1.6 (Denominator bound for bounded partial quotients).**

$$\forall(\alpha:\mathbb{R})(B k:\mathbb{N}),\operatorname{Irrational}(\alpha)\longrightarrow\operatorname{BoundedPartialQuotients}(\alpha,B)\longrightarrow\operatorname{convergentDenominator}(\alpha,k)\leq(B+1)^{k}$$

*Proof.* Machine-checked in Lean as `D5/S1/Phase/CharacteristicPalindromeContinuants.pinned_denominator_le_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Stream index k represents the partial quotient a_(k+1). With each coefficient at most B, monotonicity and the recurrence bound the next denominator by (B + 1) times the current denominator.

## References

- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeContinuants.BoundedPartialQuotients`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeContinuants.convergentDenominator`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeContinuants.convergentNumerator`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeContinuants.pinned_convergent_bezout`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeContinuants.pinned_convergent_bounds`
- Truth anchor: `D5/S1/Phase/CharacteristicPalindromeContinuants.pinned_denominator_le_pow`
- Dependency: [D5/S1/Phase/CharacteristicPalindromeScoreCore](CharacteristicPalindromeScoreCore.md)
