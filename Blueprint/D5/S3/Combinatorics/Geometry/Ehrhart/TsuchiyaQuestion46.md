# Tsuchiya Question 4.6

## Abstract

Tsuchiya Question 4.6

**Theorem 1.1 (tsuchiya_question_4_6).**

$$\forall d \in \mathbb{N},\; \forall P \in \operatorname{LatticePolytope}\left(d\right),\; \forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall k \in \mathbb{N},\; 2 \le b \Rightarrow \left(2 \le k \Rightarrow \left(\operatorname{hStar}\left(d, \operatorname{ehrhart}\left(\operatorname{carrier}\left(P\right)\right)\right) = 1 + a \cdot t^{k} + b \cdot t^{2 \cdot k} \Rightarrow \operatorname{normalizedVolume}\left(\operatorname{carrier}\left(P\right)\right) \le 14 \cdot \left(b + 1\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.tsuchiya_question_4_6` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Akiyoshi Tsuchiya (2026). *Scott-type inequalities for trinomial h*-polynomials*. URL: <https://arxiv.org/abs/2610.35287v1>.

*Commentary.*

In every dimension d, let P be any lattice polytope in its affine-lattice coordinates. For natural coefficients a and b and a natural exponent k with b at least two and k at least two, assume its Ehrhart numerator equals one plus a times the kth power of the variable plus b times its (2k)th power. Then the normalized volume of P is at most fourteen times b plus fourteen. The constant is uniform in all these inputs, including a equal to zero. Restricting to a at least one answers the published question with the positive absolute constant fourteen. The displayed t is the formal power-series indeterminate. The coefficients are cast into the integers in the numerator and b is cast into the reals in the bound.

Since k is at least two, the coefficient of t vanishes, so the polytope is a simplex whose integral points are exactly its vertices. The height fibers of the torus kernel are its Ehrhart coefficients, so each nonzero element has height k or 2k and exactly b have height 2k. Opposite heights count the nonzero coordinates. Since b is at least two, the finite-group order bound applies, and the order equals the normalized volume by the two determinant identities.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.tsuchiya_question_4_6`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume](LatticeSimplexVolume.md)
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/TwoHeightCardinality](TwoHeightCardinality.md)
