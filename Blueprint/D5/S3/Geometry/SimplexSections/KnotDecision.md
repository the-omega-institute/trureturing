# Knot signs locate the maximal simplex section

## Abstract

Derivative signs at the ordered vertex heights determine the location of the maximal parallel simplex section.

**Definition 1.1 (Lagrange denominator).**

$$D_{i}=\prod_{j\neq i}(c_{i}-c_{j})$$

*Formalization.* `D5/S3/Geometry/SimplexSections/KnotDecision.denominator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Marichal (2026). *Slices and sections of simplices: formulas, history, and the state of the art*. URL: <https://arxiv.org/abs/2612.27755v1>.

*Commentary.*

The product runs over every other vertex height. Strict ordering makes every factor nonzero.

**Definition 1.2 (Signed truncated-power profile).**

$$P_{p}(x)=(-1)^{n}\sum_{i=0}^{n}\frac{\max(x-c_{i},0)^{p}}{D_{i}}$$

*Formalization.* `D5/S3/Geometry/SimplexSections/KnotDecision.profile` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Marichal (2026). *Slices and sections of simplices: formulas, history, and the state of the art*. URL: <https://arxiv.org/abs/2612.27755v1>.

*Commentary.*

The left-truncated power is zero below its knot for positive exponent. The section uses exponent n minus one and the normalized derivative uses exponent n minus two.

**Definition 1.3 (Score at a knot).**

$$K_{p,j}=(-1)^{n}\sum_{i<j}\frac{(c_{j}-c_{i})^{p}}{D_{i}}$$

*Formalization.* `D5/S3/Geometry/SimplexSections/KnotDecision.knotScore` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Marichal (2026). *Slices and sections of simplices: formulas, history, and the state of the art*. URL: <https://arxiv.org/abs/2612.27755v1>.

*Commentary.*

Only strictly earlier knots contribute. This finite expression uses the actual vertex heights and exact arithmetic.

**Theorem 1.4 (Exact knot hit or adjacent sign change).**

$$\begin{aligned}n\geq 3, 0\leq i<j\leq n\implies c_{i}<c_{j}, S=P_{n-1}, F=P_{n-2},\\S'(x)=(n-1)F(x), F(c_{j})=K_{n-2,j},\\\exists z^{*}\in (c_{1},c_{n-1}), \forall x\neq z^{*}, S(x)<S(z^{*}),\\c_{0}<x<c_{n}\implies  (F(x)>0\iff x<z^{*})\land (F(x)=0\iff x=z^{*})\land (F(x)<0\iff z^{*}<x),\\(\exists! j, 0<j<n\land K_{n-2,j}=0)\lor (\exists! j, 0\leq j<n\land K_{n-2,j}>0\land K_{n-2,j+1}<0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/SimplexSections/KnotDecision.knot_decision` (`✓ std3`). ∎

*Resolves.* `Problems/marichal-2026-simplex-section-knot-interval` (proved) by `D5/S3/Geometry/SimplexSections/KnotDecision.knot_decision`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"marichal-2026-simplex-section-knot-interval","declaration_gid":"D5/S3/Geometry/SimplexSections/KnotDecision.knot_decision","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Marichal (2026). *Slices and sections of simplices: formulas, history, and the state of the art*. URL: <https://arxiv.org/abs/2612.27755v1>.

*Commentary.*

Write n as m plus three. The scalar profile has a unique strict global maximizer between the first and last interior knots. Throughout the open support, the sign of the normalized derivative gives the side of the maximum, with equality exactly at the maximum. A zero score at an interior knot identifies the exact level. Otherwise the unique adjacent positive-to-negative pair bounds it.

The first and last interior scores have opposite signs. Lagrange interpolation annihilates the full power sum and gives the right-hand expression. Repeated Rolle steps reduce any two interior zeros to too many zeros in degree one. The slope on each degree-one cell is a nonzero multiple of the highest coefficient of the interpolating polynomial for step data. A drop in degree would leave its nonzero derivative with more roots than its degree allows, because Rolle supplies one root in every gap where the step data agree.

For Marichal's fixed nonzero normal, take the sorted dot products of that normal with the actual vertices of a full-dimensional simplex. Equation (4.2) identifies intrinsic section volume with the scalar profile times the positive product of the dimension, the Euclidean length of the normal, and the volume of the simplex. That constant preserves the maximizing level. Proposition 4.8 gives the matching critical-point characterization. This literature identification supplies the geometric application to Section 5(a). The Lean statement concerns the scalar profile and the geometric identity is a literature input.

## References

- Truth anchor: `D5/S3/Geometry/SimplexSections/KnotDecision.denominator`
- Truth anchor: `D5/S3/Geometry/SimplexSections/KnotDecision.knotScore`
- Truth anchor: `D5/S3/Geometry/SimplexSections/KnotDecision.knot_decision`
- Truth anchor: `D5/S3/Geometry/SimplexSections/KnotDecision.profile`
