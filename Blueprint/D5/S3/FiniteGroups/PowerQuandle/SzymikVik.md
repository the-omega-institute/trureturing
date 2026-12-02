# Finite groups with isomorphic power quandles

## Abstract

Two nonisomorphic groups of order 6561 have isomorphic underlying power quandles.

**Theorem 1.1 (Szymik–Vik Question 3.4).**

$$\exists (G,H : Type) (g : Group(G)) (h : Group(H)) (u : Finite(G)) (v : Finite(H)), card(G) = 6561 \land card(H) = 6561 \land \neg Nonempty(G \equiv^{*} H) \land (\exists (f : G \equiv H), f(1) = 1 \land (\forall (x,y : G), f(x y x^{-1}) = f(x) f(y) f(x)^{-1}) \land (\forall (x : G) (n : \mathbb{Z}), f(x^{n}) = f(x)^{n}))$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerQuandle/SzymikVik.question_3_4` (`✓ std3`). ∎

*Resolves.* `Problems/szymik-vik-2025-power-quandle-question-3-4` (proved) by `D5/S3/FiniteGroups/PowerQuandle/SzymikVik.question_3_4`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"szymik-vik-2025-power-quandle-question-3-4","declaration_gid":"D5/S3/FiniteGroups/PowerQuandle/SzymikVik.question_3_4","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Markus Szymik and Torstein Vik (2025). *Groups, conjugation and powers*. DOI: [10.2140/involve.2025.18.387](https://doi.org/10.2140/involve.2025.18.387). URL: <https://arxiv.org/pdf/2111.08998v2>.

*Acknowledgement.* Urban Jezernik and Primož Moravec (2015). *Universal commutator relations, Bogomolov multipliers, and commuting probability*. DOI: [10.1016/j.jalgebra.2014.12.034](https://doi.org/10.1016/j.jalgebra.2014.12.034). URL: <https://arxiv.org/pdf/1307.6533v2>.

*Commentary.*

Question 3.4 asks for two nonisomorphic finite groups with isomorphic underlying power quandles. Definition 1.1 and Example 1.2 specify one bijection that preserves the identity, left conjugation and every integer power. Both groups in this construction have order 6561.

The first group adds an alternating bilinear form to the four central coordinates. The second adds its projection to three central coordinates and adjoins an independent fourth coordinate. The quotient in this construction is the p = 3 case of Jezernik–Moravec's group in Theorem 2.13, arXiv:1307.6533v2. Their commutativity-preserving extensions provide the framework for the projection.

For base vectors (a,b,c,d) and (A,B,C,D), the form has coordinates (aB−bA, bC−cB, bD−dB, cD−dC). The projection sends z to (z₁₂−z₃₄, z₂₃, z₂₄). Its kernel is spanned by (1,0,0,1). The unit is the zero tuple and inversion negates the coordinates.

For each base vector, a linear functional on the central coordinates sends the kernel generator to one, annihilates the bilinear form with that base vector, and stays unchanged when the base vector is scaled by a nonzero residue. The bijection keeps the base vector and the three projected coordinates. It uses this functional for the fourth coordinate. The inverse lifts the projected coordinates and adjusts by a multiple of the kernel generator. Conjugation adds twice the bilinear form, so the functional preserves the last coordinate of the conjugated element. All integer powers act by scalar multiplication, including the zero residue and negative exponents.

Every central element of the first group is a product of four commutators. In the second group, the last-coordinate homomorphism kills all commutators and is nontrivial on the center. Pulling a central element with last coordinate one back through a multiplicative isomorphism contradicts these properties.

## References

- Truth anchor: `D5/S3/FiniteGroups/PowerQuandle/SzymikVik.question_3_4`
