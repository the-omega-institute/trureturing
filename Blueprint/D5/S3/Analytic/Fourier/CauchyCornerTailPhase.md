# Open phase range of the physical Cauchy cycle

## Abstract

Exact cyclic phase range on the physical half-line Cauchy support.

**Theorem 1.1 (Sharp range in every cycle degree at least two).**

$$\forall (m: \mathbb{R}), \forall (N: \mathbb{R}), \forall (k: \mathbb{N}), \forall (b: \mathbb{R}), 0< m\implies 0< N\implies 0< b\implies 2\le k\implies \forall (z: \mathbb{R}), (\exists p \in (\operatorname{Fin}\left(k\right) \to \mathbb{R})\times (\operatorname{Fin}\left(k\right) \to \mathbb{R}),\; (\forall (i: \operatorname{Fin}\left(k\right)), 0< p_{1}(i)< m) \land \left((\forall (i: \operatorname{Fin}\left(k\right)), N< p_{2}(i)) \land \sum_{i \in \operatorname{Fin}\left(k\right)} (\operatorname{arctan}\left(\frac{b}{p_{2}(i)+p_{1}(i)}\right)-\operatorname{arctan}\left(\frac{b}{p_{2}(i)+p_{1}(\operatorname{finRotate}\left(k, i\right))}\right)) = z\right)) \Leftrightarrow -\operatorname{real}\left(\left\lfloor\frac{k}{2}\right\rfloor\right) \cdot (\operatorname{arctan}\left(\frac{b}{N}\right)-\operatorname{arctan}\left(\frac{b}{N+m}\right))< z< \operatorname{real}\left(\left\lfloor\frac{k}{2}\right\rfloor\right) \cdot (\operatorname{arctan}\left(\frac{b}{N}\right)-\operatorname{arctan}\left(\frac{b}{N+m}\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCornerTailPhase.cauchy_corner_tail_phase_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinates of p are the output tuple u and the input tuple v. The permutation finRotate(k, i) adds one modulo k. The symbol real casts the natural floor to the reals.

On the physical support (0, m) × (N, ∞), take a = b or a = −b. The physical reciprocal (a − i(u + v))⁻¹ equals i times Kₐ(u, v) = (u + v + ia)⁻¹. In the alternating cyclic product, the i from each factor cancels the −i from its conjugated partner. Since u + v is positive, the argument of Kₐ(u, v) is −sgn(a) arctan(b/(u + v)). The product therefore has positive modulus and its factor arguments sum to −sgn(a) times the displayed scalar. The displayed sum is exactly the source's Θ after shifting its one-based cyclic indexing to Fin(k). Setting the upper input endpoint to infinity makes both upper-end arctangent terms in the source radius vanish. The source's half-line phase-range assertion then gives precisely the displayed equivalence. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7671081596

At input N the reference edge differences telescope. Their positive and negative variations have the same total T. Each variation has magnitude at most R, the difference of the two output-endpoint arctangents at N. The disjoint sign classes imply that the smaller class has at most floor(k/2) edges, so T is at most floor(k/2) R. The arctangent subtraction formula makes the denominator strictly increase with input on an ascending edge. Reversing an edge reverses its difference, and tied edges give zero. Thus each nonzero physical edge lies strictly between zero and its reference value. A nonzero edge makes both sum bounds strict, and an all-zero sum is interior.

For attainment, alternate x = (m/2)t(1−t) and y = m−x. Put input N/t on each nonwrapping even edge and N/(1−t) on the rest. Subtract the telescoping contribution with constant input N/(1−t). The remaining edges are indexed by j ↦ 2j for 0 ≤ j < floor(k/2), and each gives the same difference of contributions from x to y. The chart arctan(br/(N+wr)) extends each reciprocal-input arctangent continuously to r = 0 and has positive denominator on the closed path. The phase extends continuously to t = 0 and t = 1 with the two stated endpoints. Each interior value has an intermediate parameter in (0, 1), where both tuples meet the strict physical support conditions.

The preregistered claim is the half-line case for positive m, N and shift magnitude b, with arbitrary natural k ≥ 2. https://github.com/the-omega-institute/trureturing-requests/issues/2052

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCornerTailPhase.cauchy_corner_tail_phase_range`
