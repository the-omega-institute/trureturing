# Inverting consecutive Chebyshev readouts

## Abstract

A sharp central denominator gives an explicit and stable inverse of four signed Chebyshev readings.

Let x ∈ [−1,1] and C_j(x) = T_j(x), where T_j is the first-kind Chebyshev polynomial. For a rotation block of angle θ = arccos x, C_j(x) = cos(jθ) is the signed top-left entry of its j-th power. The four readings are (a,b,c,d) = (C_(k−1), C_k, C_(k+1), C_(k+2))(x), with k ≥ 1. The Lean index n is k−1.

**Theorem 1.1 (Sharp floor for the larger central reading).**

Lean statement: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.sharp_pivot_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.sharp_pivot_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write α = π/(2k+1) and δ = sin(α/2). The larger central magnitude max(|b|,|c|) is at least δ, with equality exactly at x = ±cos α.

Choose signed residuals u and v of kθ and (k+1)θ from the nearest half-integer multiples of π. Each residual lies in [−π/2,π/2], and the corresponding magnitude is the sine of its absolute value. The combination (k+1)u − kv is an odd multiple of π/2. If both magnitudes are at most δ, monotonicity of sine bounds both residuals by α/2 in absolute value. The odd multiple then forces both bounds to be equalities with opposite signs. Hence θ equals ±α modulo π and |x| = cos α. At θ = α the central phases are π/2 ∓ α/2, and Chebyshev parity preserves both magnitudes under reflection.

**Theorem 1.2 (Error bound for the measured pivot).**

Lean statement: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.measured_pivot_stability`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.measured_pivot_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let (A,B,C,D) differ from (a,b,c,d) by at most E in each coordinate. Write P_x = max(|b|,|c|) and P_r = max(|B|,|C|). The measured magnitude satisfies P_r ≥ P_x−E. Use (A+C)/(2B) when |B| ≥ |C| and (B+D)/(2C) otherwise. When P_r > 0, the estimate and its clipping to [−1,1] both differ from x by at most (1+|x|)E/P_r. If E < P_x, both errors are at most (1+|x|)E/(P_x−E). Since P_x ≥ δ, the condition E < δ gives the uniform bound (1+|x|)E/(δ−E), which is at most 2E/(δ−E).

The triangle inequality transfers the exact pivot magnitude to the measured maximum. For the first branch the recurrence a+c = 2xb leaves the numerator residual (A−a)+(C−c)−2x(B−b). Its absolute value is at most 2(1+|x|)E. The recurrence b+d = 2xc gives the same bound in the second branch. Clipping to [−1,1] cannot increase the distance to x because x is in that interval and clipping fixes x. The interval hypothesis is needed for the clipped bound. At k = 1, x = 2 and E = 0, the exact readings are (1, 2, 7, 26), so P_r = 7 and the measured estimate (2+26)/(2·7) is 2. Clipping gives 1, with error 1 even though the bound is zero. At x = cos α an error of δ in each central coordinate can zero both pivots. Optimal weighted error constants for the estimator and its clipping are outside this result.

**Theorem 1.3 (Two rational reconstructions).**

Lean statement: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At zero error the measured-pivot formula recovers x. Multiplying the two recurrences by b and c respectively and adding also gives x = (b(a+c)+c(b+d))/(2(b²+c²)). The sharp central floor ensures b²+c² > 0.

**Theorem 1.4 (Stability between two exact blocks).**

Lean statement: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.exact_pair_stability`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.exact_pair_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When each reading at x differs from its counterpart at y by at most E, the recurrence at y and the pivot at x give |x−y| ≤ (1+|y|)E/P_x, where P_x is the larger central magnitude at x. Exchanging x and y gives (1+|x|)E/P_y, so the smaller of the two bounds applies. Both pivots are at least δ, giving |x−y| ≤ (1+min(|x|,|y|))E/δ ≤ 2E/δ. This uses no upper restriction on E. The optimal weighted constant and the optimal uniform inverse Lipschitz constant are outside this result.

**Theorem 1.5 (Exact fibers of the first three readings).**

Lean statement: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.triple_collision_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.triple_collision_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For x,y ∈ [−1,1], the first three readings agree exactly when x = y or when k is odd, y = −x and C_k(x) = 0. A nonzero central reading determines x by the recurrence. At a central zero, cosine addition gives C_(k+1)(x)² = 1−x², so equality of right readings forces y = ±x. The sharp central floor ensures the right reading is nonzero, and Chebyshev parity permits a distinct reflection at a central zero exactly when k is odd and x ≠ 0. At k = 1, T_1(x) = x, so the only central zero is x = 0 and the first three readings determine x uniquely.

The qualitative embedding criterion and polynomial inversion for pairwise coprime indices are in Freudenburg and Freudenburg, Curves Defined by Chebyshev Polynomials, Proposition 4.1 and Remark 4.1 (arXiv:0902.3440). Koseleff and Pecker calculate planar crossings in Chebyshev Knots, Proposition 2 and §3 (arXiv:0812.1089), and use the recurrence for even centers in Harmonic Knots, §4.1 (arXiv:1203.4376). These give the qualitative context for the consecutive fibers and the four-reading inverse.

## References

- Truth anchor: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.exact_pair_stability`
- Truth anchor: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.measured_pivot_stability`
- Truth anchor: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.reconstruct`
- Truth anchor: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.sharp_pivot_floor`
- Truth anchor: `D5/S3/Analytic/Chebyshev/ConsecutiveReadoutInversion.triple_collision_iff`
