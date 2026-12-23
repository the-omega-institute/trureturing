# Tsuchiya Question 4.6

## Abstract

Tsuchiya Question 4.6

**Theorem 1.1 (tsuchiya_question_4_6).**

$$\forall d \in \mathbb{N},\; \forall P \in \operatorname{LatticePolytope}\left(d\right),\; \forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall k \in \mathbb{N},\; \left(2 \le k \lor a = 0\right) \Rightarrow \left(\operatorname{hStar}\left(d, \operatorname{ehrhart}\left(\operatorname{carrier}\left(P\right)\right)\right) = 1 + a \cdot t^{k} + b \cdot t^{2 \cdot k} \Rightarrow \left(\operatorname{normalizedVolume}\left(\operatorname{carrier}\left(P\right)\right) = 1 + a + b \land \left(\left(2 \le b \lor a = 0\right) \Rightarrow \operatorname{normalizedVolume}\left(\operatorname{carrier}\left(P\right)\right) \le 14 \cdot \left(b + 1\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.tsuchiya_question_4_6` (`✓ std3`). ∎

*Resolves.* `Problems/tsuchiya-2026-question-4-6` (proved) by `D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.tsuchiya_question_4_6`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"tsuchiya-2026-question-4-6","declaration_gid":"D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.tsuchiya_question_4_6","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Akiyoshi Tsuchiya (2026). *Scott-type inequalities for trinomial h*-polynomials*. URL: <https://arxiv.org/abs/2610.35287v1>.

*Commentary.*

Let P be a lattice polytope in affine-lattice coordinates. For natural a, b and k with either k at least two or a equal to zero, suppose its Ehrhart numerator is one plus a times the kth power of the variable plus b times its (2k)th power. The normalized volume equals one plus a plus b for every b. The bound fourteen times the quantity b plus one applies when b is at least two or a is zero. When a is zero the exact volume is b plus one. The displayed t is the formal power-series indeterminate. The numerator uses integer coefficients and the volume uses real casts. Taking a at least one, b at least two and k at least two gives the published question with the single positive real constant fourteen.

The exponent condition makes the linear coefficient vanish, so P is a simplex whose lattice points are its vertices. Its height-zero fiber is the identity. For k equal to zero the constant coefficient forces a and b to vanish, and every element has height zero. For positive k the disjoint fibers at zero, k and 2k have sizes one, a and b. The lattice index and simplex volume formulas identify their total with normalized volume. Opposite heights count the nonzero coordinates. The finite-group order estimate then applies when b is at least two.

The exponent condition is needed for this simplex proof. The rectangle with sides two and three has k equal to one, a equal to nine and b equal to two. Its Ehrhart polynomial is (2j+1)(3j+1) and its normalized volume is twelve. Equality for arbitrary polytopes in the positive linear coefficient case needs a general volume argument. Tsuchiya's Theorem 1.2 gives an estimate linear in b for a quadratic numerator when k equals one and b is at least two.

At b equal to one and positive a, Proposition 1.3 and Remark 1.4 give examples of volume 9k for powers of three. At k equal to nine the volume is eighty-one with a equal to seventy-nine, exceeding twenty-eight. The same family gives unbounded volume along nonsquarefree exponents. At b equal to zero, take the Reeve tetrahedron with fourth vertex (1,1,m) and the other vertices zero and the first two unit vectors. Its nonidentity representatives all have height two, so k is two, a is m minus one and its volume is m. Thus there is no bound depending only on b across all the inputs to the volume equality. Example 4.5 gives volume four times the quantity b plus one in the question's range.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.tsuchiya_question_4_6`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume](LatticeSimplexVolume.md)
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/TwoHeightCardinality](TwoHeightCardinality.md)
