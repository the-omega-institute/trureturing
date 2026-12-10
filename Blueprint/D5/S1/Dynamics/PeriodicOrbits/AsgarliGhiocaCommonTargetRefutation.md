# Asgarli–Ghioca Question 9.9

## Abstract

Over the algebraic closure of the field with two elements, the degree-twelve polynomial g(z) = z + (z⁴ + z)³ has an empty common-target parameter set for the marked triple (0, 1, ω), where ω² + ω + 1 = 0, for independently chosen positive iterate times.

**Definition 1.1 (The universal common-target claim).**

$$\operatorname{claim}\iff (\forall p\in \mathbb{N}, \operatorname{Prime}(p)\implies \forall g\in K_{p}[z], \operatorname{deg}(g)\geq2\land \neg (\forall x,y\in K_{p}, g(x+y)=g(x)+g(y))\implies \forall \alpha_{1},\alpha_{2},\beta\in K_{p}, \operatorname{Infinite}(\{\lambda\in K_{p}\mid \exists m,n\in \mathbb{N}_{>0}, g_{\lambda}^{m}(\alpha_{1})=g_{\lambda}^{n}(\alpha_{2})=\beta\}))$$

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.claim` (`✓ std3`).

*Citation.* Shamil Asgarli and Dragos Ghioca (2026). *Collision of orbits for families of polynomials defined over fields of positive characteristic*. DOI: [10.1007/s00209-026-04043-2](https://doi.org/10.1007/s00209-026-04043-2). URL: <https://arxiv.org/abs/2508.06279v2>.

*Commentary.*

Question 9.9, equation (9.4.3), quantifies over every prime p. The coefficients of g, all three marked points and the parameter belong to Kₚ, the algebraic closure of the prime field. The degree is at least two and evaluation of g fails additivity for some x and y in Kₚ.

Write gλ(z) = g(z) + λ. The superscripts m and n denote compositional iterates at two independently chosen positive times, as in §1.1. Lean expresses positivity by 0 < m and 0 < n and infinitude by Set.Infinite.

**Theorem 1.2 (An empty common-target parameter set).**

$$\neg (\forall p\in \mathbb{N}, \operatorname{Prime}(p)\implies \forall g\in K_{p}[z], \operatorname{deg}(g)\geq2\land \neg (\forall x,y\in K_{p}, g(x+y)=g(x)+g(y))\implies \forall \alpha_{1},\alpha_{2},\beta\in K_{p}, \operatorname{Infinite}(\{\lambda\in K_{p}\mid \exists m,n\in \mathbb{N}_{>0}, g_{\lambda}^{m}(\alpha_{1})=g_{\lambda}^{n}(\alpha_{2})=\beta\}))$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/asgarli-ghioca-2026-common-target` (refuted) by `D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"asgarli-ghioca-2026-common-target","declaration_gid":"D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shamil Asgarli and Dragos Ghioca (2026). *Collision of orbits for families of polynomials defined over fields of positive characteristic*. DOI: [10.1007/s00209-026-04043-2](https://doi.org/10.1007/s00209-026-04043-2). URL: <https://arxiv.org/abs/2508.06279v2>.

*Commentary.*

Over the algebraic closure of the field with two elements, put A(z) = z⁴ + z and g(z) = z + A(z)³. Its degree is twelve. Choose ω with ω² + ω + 1 = 0 and t with A(t) = 1. Then A(ωt) = ω and A(t + ωt) = ω + 1. Each of 1, ω and ω + 1 cubes to 1. Consequently g(t + ωt) = t + ωt + 1 and g(t) + g(ωt) = t + ωt, so g is nonadditive.

Fourth powers are additive in characteristic two. For each c in the four-element subfield, c⁴ = c, so A(z + c) = A(z). Every iterate of gλ commutes with translation by c, for every parameter λ.

Write f = gλ. If f iterated m times sends 0 to ω and f iterated n times sends 1 to ω, translation by 1 gives a hit of ω + 1 from 0 at time n. Translation by ω gives f iterated 2m times at 0 equal to ω + ω = 0. Since m is positive, the orbit of 0 has a positive least period D.

Consider the translations by c that commute with every iterate of f and for which c lies on the orbit of 0. Their directions form an additive subgroup. Zero occurs at time zero. If a and b occur at times i and j, commutation for translation by b gives a + b at time i + j, and translations compose by addition. Each direction is its own negative in characteristic two.

Send each direction to its first hit time modulo D. Two times reach the same orbit point exactly when they agree modulo D, so the return index is well defined and injective. The hit at i + j shows that the map is an additive homomorphism into the cyclic group ℤ/Dℤ (ZMod D in Lean). Every direction is killed by doubling, so its index lies in the two-torsion subgroup, which has at most two elements. The hypothesized hits put ω and ω + 1 in the subgroup, and their sum is 1. Since ω is neither 0 nor 1, these are four distinct directions counting 0, contradicting injectivity.

The contradiction gives an empty parameter set for the marked triple (0, 1, ω) over the entire algebraic closure, for all positive m and n. For this polynomial, Question 9.10 therefore has minimum s = 2, the smallest value allowed by that question.

## References

- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.claim`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.result`
