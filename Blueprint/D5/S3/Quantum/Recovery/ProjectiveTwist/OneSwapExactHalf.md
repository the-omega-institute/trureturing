# The exact-half exclusion and a physical filter of at most four signed pivots

## Abstract

The fixed-source one-swap pivot filter

**Theorem 1.1 (Literal Bézout identity for the exact-half equations).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.exact_bezout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.exact_bezout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the original coefficient polynomials, BM times M plus BC times C equals s times (12s − 1) squared times the quartic.

**Theorem 1.2 (The remaining quartic is strictly positive over the ordered field).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.quartic_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.quartic_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quartic equals (4s² − 2s)² + 12(s − 1/3)² + 5/3.

**Theorem 1.3 (The literal exact-half equations have no common root for s > 1/4).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.no_exact_half_common`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.no_exact_half_common` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Bézout factor is positive in this range, so M and C cannot both vanish. Wenlin Zhang (AlyciaBHZ) supplied the certificate in commit a6dedae673615f557ca1518eb49dbde297f692ef.

## The physical one-swap chart

The physical necessary filter is a written consequence of the fixed-frame theorem below, conditional on the stationary-chart transport and the proper-stabilizer exclusion. Fix the four distinct rays of the rank-two source Gram H. The actual product Gram G has rank three, the projective companion is invertible, the four coherent phases are distinct, and the stationary tester genuinely norms the error with full support. The error satisfies 0 < δ < 1/4. Consider the improper involution fixing labels 1 and 2 and interchanging labels 3 and 4.

Oppositely rephase the conjugate-permuted product Gram by the monomial gauge of the source. At fixed H this is a genuinely coherent comparator at the same δ. The stationarity slack comparison fixes its null ray and fixed-kernel uniqueness fixes the product Gram, hence also the actual joint readout K = H ∘ G. In real frames the source and companion vectors at 1 and 2 are real and the vectors at 4 conjugate those at 3. The coherent phase vector can be gauged to q = (1, −1, ζ, conj ζ). Conjugation fixes the first two ray labels and pairs the other two. The two fixed phases are real after a common phase change and their distinctness forces opposite signs. The twist and its conjugate agree projectively on three distinct source rays, so their projective class has a real representative.

Take x = H12 positive by choosing a real sign and using the opposite companion rephasing. Let a = 1 − δ and t = 1 − 2δ. The coherent off-diagonal entries satisfy 2Kij = a + δ qi conj qj, with Kij = Hij² Cij for companion Gram C. Thus C12 = u = t/(2x²). The anchor rays are distinct in both frames, so x < 1 and 0 < u < 1. Since t > 1/2, x > 1/2 and s = x² > 1/4. Invertibility gives a real signed nonzero relative scale r. In the convention where H13 = A + xB, write h3 = A h1 + B h2. Both A and B are nonzero, and the unit length of h3 gives |A|² + |B|² + 2x Re(A conj B) = 1.

Use U = H13² and V = H23². Write X = A(U + uV), Y = B(uU + V), Z = A(U − uV), W = B(uU − V), and N = |A|² + 2u Re(A conj B)r + |B|²r². In the companion frame c3 is η times (A c1 + rB c2) divided by √N for a unit phase η. The form N is positive because 0 < u < 1, B ≠ 0 and r ≠ 0. The coherent sum and difference give η(X + Yr)/√N = a and η(Z + Wr)/√N = δ conj ζ. Taking squared moduli yields P = |X + Yr|² − a²N and Q = |Z + Wr|² − δ²N, both zero.

Since a and δ are positive, the phase is recovered by η/√N = a/(X + Yr) and conj ζ = a(Z + Wr)/(δ(X + Yr)). Set Mphase = conj(A)² + 2ur conj(A)conj(B) + r²conj(B)². The remaining oriented equality is 2δa² H34² Mphase = δa conj(X + Yr)² + a² conj(Z + Wr)². It follows from 2K34 = a + δζ² and c4 = conj c3. Require ζ nonreal, retain the rank and invertibility conditions, and apply the original full-support stationary tester to the recovered coherent readout. Modulus roots supply candidates for these further conditions.

## The determinant and its exceptional case

Let α = |A|², β = |B|², g = Re(A conj B), p = |U|², qcross = |V|² and v = u². Put w = 4 Re(U conj V) − 2s, j = 4 Re(U conj V A conj B), and L = 2(p + qcross) − 1/2 − 2s²v. The coefficients of P + Q in increasing powers of r are α[L − 2qcross(1 − v)], 2ugL, β[L − 2p(1 − v)]. Those of P − Q are αwu, 2vgw + (1 − v)j, βwu.

If both quadratics vanish identically at an admissible δ, their sum has zero constant and leading terms. Subtraction after dividing by α and β gives p = qcross. The middle term then gives g = 0 since L = 2qcross(1 − v) > 0 and u > 0. The crossed norm difference before squaring equals (1 − s)(α − β), so α = β. Hence h3 is proportional to h1 ± i h2. The real linear isometry interchanging h1 and h2 sends h3 to the ray of h4 and conversely. In fact α = β alone suffices by proportionality of (B,A) and (conj A,conj B). This complex unitary induces a nontrivial proper Bloch rotation. Under the proper-stabilizer exclusion for the physical chart, this rules out α = β, so the crossed norm identity gives p ≠ qcross.

Write Si and Di for the sum and difference coefficients. The determinant from their three two-by-two minors is (S2 D0 − S0 D2)² − (S2 D1 − S1 D2)(S1 D0 − S0 D1). It vanishes at every common root. At u = ±1 each row is proportional to the coefficients of N. In general the determinant is αβ(1 − v)² times the residual R(v) = k v + Fp(v) Fq(v), where k = 4αβw²(p − qcross)². Here Fp(v) = j(2qcross − 1/2) + [j(2p − 2s²) − 4pgw]v, and Fq is obtained by interchanging p and qcross. Since t = 2su, the determinant has the factor (t² − 4x⁴)² and its residual has degree at most two in t², up to a fixed nonzero scale.

For a common root the difference equation is wuN + (1 − v)jr = 0. Hence w and j vanish together or are both nonzero. For J = (A + xB) conj(xA + B), put E = Re J and I = Im J. The frame normalization gives E = x + (1 − s)g and I = (1 − s) Im(A conj B). Simultaneous vanishing gives E² − I² = s/2 and (s/2)(E − x) = 2EI², hence (E + x)(2E − x)² = 0. E = x/2 contradicts E² − I² = s/2. At E = −x the norm of A + B multiplied by 1 − s would have squared-norm expression (1 − x)(1 − 3x) < 0. Thus w and j are nonzero whenever the chart has a signed pivot.

If the residual were zero, its constant coefficient would force p = 1/4 or qcross = 1/4. Because these are fourth powers of the overlap moduli, exactly one squared overlap would be 1/2. Swap the anchors to take p = 1/4. Then Fq has zero constant coefficient. A zero slope for Fq leaves the positive term k v. Otherwise the quadratic coefficient forces the slope of Fp to vanish, giving gw = j(1/2 − 2s²). Substitution makes the linear coefficient k + s²j²(4qcross − 1)², which is positive. This coefficient argument excludes the identity case directly on P and Q.

In Wenlin Zhang's written exact-half reduction, the zero case of the discriminant parameter coalesces the reflected rays and the nonzero case yields M(s,z) = C(s,z) = 0. Vanishing Im(A conj B) in the real frame would indeed coalesce those rays. The written reduction gives the resultant factor 32s²(12s − 1)² times the positive quartic. The identification of the discriminant parameter and the substitutions into the literal M and C remain unverified here. Conditional on those substitutions, the literal exclusion above applies because s > 1/4.

In the discriminant comparison suppose W ≠ 0, H ≠ 0, A² = W², 2AB = 0, B² + 2AC = 2Wf − 4H, and C² = f², with these letters denoting scalar coefficients. Then A ≠ 0, B = 0 and (AC)² = (Wf)². Applying Mathlib's eq_or_eq_neg_of_sq_eq_sq gives AC = Wf or AC = −Wf. The first case forces H = 0. The second gives H = Wf. This application uses the original ordered-field hypotheses.

**Theorem 1.4 (At most two errors and at most one nonzero signed scale per error in a fixed normalized frame).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.chart_pivot_filter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.chart_pivot_filter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any x ∈ ℝ and A, B ∈ ℂ with 1/2 < x < 1, A ≠ 0, B ≠ 0, |A|² + |B|² + 2x Re(A conj B) = 1, and |A|² ≠ |B|². Use U = (A + xB)² and V = (xA + B)², and the modulus equations P and Q defined above with u(δ) = (1 − 2δ)/(2x²). There exists a finite set of real errors of cardinality at most two. For every real δ there exists a finite set of real scales of cardinality at most one. Every real r with 0 < u(δ) < 1, r ≠ 0, P(δ,r) = 0, and Q(δ,r) = 0 satisfies δ ∈ errors and r ∈ scales. Either sign of a nonzero real scale is allowed. Equal coefficient norms lie outside this theorem's hypotheses.

The nonzero residual has at most two roots in v. On 0 < u < 1 the inverse is δ = (1 − 2x²√v)/2. At a common root, S₂(P − Q) − D₂(P + Q) gives (S₂D₁ − S₁D₂)r + (S₂D₀ − S₀D₂) = 0. Its constant term is 2αβwu(qcross − p)(1 − u²), which is nonzero in an inhabited solution fiber. The linear coefficient must then also be nonzero, so the fiber has at most one scale. Empty solution fibers require no scale.

This implies the original necessary bound of at most two errors and at most four signed pivots for each fixed admissible physical source, conditional on the written transport. The stationary comparison, real-frame transport, proper-stabilizer exclusion, discriminant identification and literal substitutions into M and C remain open in Lean. The oriented equality, phase, rank, invertibility and full-support tester conditions still apply to physical candidates. The double-swap chart and general RT remain open.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.chart_pivot_filter`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.exact_bezout`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.no_exact_half_common`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/OneSwapExactHalf.quartic_positive`
