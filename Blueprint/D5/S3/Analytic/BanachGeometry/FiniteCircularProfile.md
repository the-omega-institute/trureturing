# Sine profiles and balanced phase counts

## Abstract

The sine profile of consecutive phase sums is maximized in aggregate by balanced part sizes.

Let m ≥ 2, α = π/m and ω = exp(2πi/m). Write g(s) = sin(sα)/sin α.

**Theorem 1.1 (Sum of consecutive phases).**

$$\sum_{k < s} e^{ic}\omega^{k} = e^{i(c+(s-1)\alpha)}g(s)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/BanachGeometry/FiniteCircularProfile.consecutive_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haiying Li, Yijia Zhao, Yongjin Li (2026). *Circular von Neumann–Jordan Constants in Complex Banach Spaces*. DOI: [10.48550/arXiv.2611.29266](https://doi.org/10.48550/arXiv.2611.29266). URL: <https://arxiv.org/abs/2611.29266v1>.

*Commentary.*

For every natural size s and real starting angle c, the geometric sum gives the displayed identity. For 0 ≤ s ≤ m, its modulus is g(s).

**Theorem 1.2 (Balanced part sizes).**

$$\sum_{j} g(s_{j}) \leq (n-r)g(q)+rg(q+1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/BanachGeometry/FiniteCircularProfile.profile_sum_le_balanced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haiying Li, Yijia Zhao, Yongjin Li (2026). *Circular von Neumann–Jordan Constants in Complex Banach Spaces*. DOI: [10.48550/arXiv.2611.29266](https://doi.org/10.48550/arXiv.2611.29266). URL: <https://arxiv.org/abs/2611.29266v1>.

*Commentary.*

For m ≥ 2 and n ≥ 1, let the n nonnegative integer sizes add to m, with q the integer quotient of m by n and r its remainder. Discrete differences of g decrease over 0 through m. When n > 1, the line through the values at q and q + 1 bounds the discrete profile from above. Summing the line gives the inequality. When n = 1, there is one part of size m.

## References

- Truth anchor: `D5/S3/Analytic/BanachGeometry/FiniteCircularProfile.consecutive_sum`
- Truth anchor: `D5/S3/Analytic/BanachGeometry/FiniteCircularProfile.profile_sum_le_balanced`
