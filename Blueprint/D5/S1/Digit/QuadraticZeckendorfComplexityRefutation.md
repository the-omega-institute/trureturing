# Maximum order complexity along squares

## Abstract

The Zeckendorf parity word along squares has maximum order complexity at least a constant times the cube root of the prefix length.

Jamet, Popoli and Stoll state Conjecture 3 on page 18 of arXiv:2106.09959v1. Definition 1 uses the least positive number of inputs of a feedback polynomial over the field with two elements, with separate values zero and N minus one for the two constant-history cases. The sampled bit is the parity of the number of occupied indices in the canonical Zeckendorf expansion. In the lower bound, phi is the golden ratio (1 + sqrt(5))/2.

**Theorem 1.1 (A cube-root lower bound).**

$$\forall N \in \mathbb{N},\; prefixLength\left(8\right) \le N \Rightarrow \frac{N^{\frac{1}{3}}}{5^{\frac{1}{3}} \cdot phi^{6}} < M\left(b, N\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.square_complexity_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For even a at least eight, the histories starting at Lucas indices 3a+2 and 3a+6 have equal counts of occupied Fibonacci indices for every offset below F_a. The lower part, the Lucas multiple and the upper part of each square have separated supports. The relative digits of the Lucas multiple translate with its center, as in Stoll's Proposition 2.5. At offset L_a the canonical supports have nine and ten indices. The first unequal successor precludes a feedback polynomial of any length up to F_a. Prefix monotonicity and the growth of the Lucas indices give the bound for every N at least L_30 + L_8 + 1.

**Theorem 1.2 (The polynomial subsequence conjecture is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/zeckendorf-polynomial-maximum-order-complexity` (refuted) by `D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"zeckendorf-polynomial-maximum-order-complexity","declaration_gid":"D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Commentary.*

The claim asks for positive lower and upper constants at exponent 1/(2d) for every integer polynomial of degree d at least two that maps the natural numbers to themselves. The monic polynomial X squared is admissible. Its cube-root lower bound eventually exceeds every constant multiple of the fourth root, contradicting the proposed upper bound.

## References

- Truth anchor: `D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.result`
- Truth anchor: `D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.square_complexity_lower`
