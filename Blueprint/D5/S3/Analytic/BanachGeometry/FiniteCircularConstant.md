# Finite circular von Neumann–Jordan constants on complex sup-norm spaces

## Abstract

A quotient–remainder formula gives the exact finite circular von Neumann–Jordan constant, with an explicit attaining pair.

Li, Zhao and Li ask for the finite upper constant when the complex sup-norm dimension is less than the phase count in arXiv:2611.29266v1, §11(4). The formula below holds for m ≥ 2 and n ≥ 1. The norm on ℂⁿ is the maximum coordinate modulus, and ωₘ = exp(2πi/m).

**Definition 1.1 (Finite phase quotient).**

$$Q_{m}(x,y)=\frac{\frac{1}{m}\sum_{k=0}^{m-1} \left(\left\lVert x+\left(\omega_{m}\right)^{k}y \right\rVert_{\infty}\right)^{2}}{\left(\left\lVert x \right\rVert_{\infty}\right)^{2}+\left(\left\lVert y \right\rVert_{\infty}\right)^{2}}$$

*Formalization.* `D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.quotient` (`✓ std3`).

*Citation.* Haiying Li, Yijia Zhao, Yongjin Li (2026). *Circular von Neumann–Jordan Constants in Complex Banach Spaces*. DOI: [10.48550/arXiv.2611.29266](https://doi.org/10.48550/arXiv.2611.29266). URL: <https://arxiv.org/abs/2611.29266v1>.

*Commentary.*

Equation (3.1) averages the squared norms over every phase k from 0 through m − 1. Its denominator is the sum of the two squared input norms. The constant is the supremum of the quotient over pairs other than (0,0).

**Theorem 1.2 (Unit norms of the attaining pair).**

$$\left\lVert x \right\rVert_{\infty}=1 \land \left\lVert y \right\rVert_{\infty}=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.extremal_norms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haiying Li, Yijia Zhao, Yongjin Li (2026). *Circular von Neumann–Jordan Constants in Complex Banach Spaces*. DOI: [10.48550/arXiv.2611.29266](https://doi.org/10.48550/arXiv.2611.29266). URL: <https://arxiv.org/abs/2611.29266v1>.

*Commentary.*

Use the natural quotient q and remainder r of m divided by n. For j = 0,…,n−1, put aⱼ = jq + min(j,r), and let sⱼ = q + 1 for j < r and sⱼ = q otherwise. Set xⱼ = 1 and yⱼ = exp(−i(2aⱼ + sⱼ − 1)π/m). Every coordinate of both vectors has modulus one, and n ≥ 1.

**Theorem 1.3 (Quotient of the explicit pair).**

$$Q_{m}(x,y)=1+\frac{(n-r)g(q)+rg(q+1)}{m}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.extremal_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haiying Li, Yijia Zhao, Yongjin Li (2026). *Circular von Neumann–Jordan Constants in Complex Banach Spaces*. DOI: [10.48550/arXiv.2611.29266](https://doi.org/10.48550/arXiv.2611.29266). URL: <https://arxiv.org/abs/2611.29266v1>.

*Commentary.*

For m ≥ 2 and n ≥ 1, the phase blocks with starts aⱼ and sizes sⱼ cover all phases. For g(s) = sin(sπ/m)/sin(π/m), the contribution of coordinate j on its own block is 2sⱼ + 2g(sⱼ). The sup norm is at least that coordinate modulus at each phase, so the sum reaches the universal upper bound.

**Theorem 1.4 (Exact constant for m ≥ 2 and n ≥ 1).**

$$\left(C_{NJ}\right)^{[m]}(\left(\ell_{\infty}\right)^{n})=1+\frac{(n-r)\sin(\frac{q\pi}{m})+r\sin(\frac{(q+1)\pi}{m})}{m\sin(\frac{\pi}{m})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.circularConstant_eq` (`✓ std3`). ∎

*Resolves.* `Problems/li-zhao-li-2026-finite-circular-constant` (proved) by `D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.circularConstant_eq`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"li-zhao-li-2026-finite-circular-constant","declaration_gid":"D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.circularConstant_eq","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Haiying Li, Yijia Zhao, Yongjin Li (2026). *Circular von Neumann–Jordan Constants in Complex Banach Spaces*. DOI: [10.48550/arXiv.2611.29266](https://doi.org/10.48550/arXiv.2611.29266). URL: <https://arxiv.org/abs/2611.29266v1>.

*Commentary.*

Let q and r be the natural quotient and remainder of m divided by n. For each input pair, assign every phase to a coordinate attaining its sup norm. The root sum on each part is bounded by the sine profile of its size. The discrete balancing inequality bounds the sum of these profiles, and 2‖x‖∞‖y‖∞ ≤ ‖x‖∞² + ‖y‖∞² gives the quotient bound. The explicit unit pair attains it, so the value is the supremum. Specializing to n < m answers §11(4). At n = 1 the formula gives 1. At n = m, q = 1 and r = 0. At n > m, q = 0 and r = m. In both cases n ≥ m the numerator of the fraction is m sin(π/m), so the value agrees with the known constant 2.

## References

- Truth anchor: `D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.circularConstant_eq`
- Truth anchor: `D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.extremal_norms`
- Truth anchor: `D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.extremal_quotient`
- Truth anchor: `D5/S3/Analytic/BanachGeometry/FiniteCircularConstant.quotient`
- Dependency: [D5/S3/Analytic/BanachGeometry/FiniteCircularSharpRoot](FiniteCircularSharpRoot.md)
