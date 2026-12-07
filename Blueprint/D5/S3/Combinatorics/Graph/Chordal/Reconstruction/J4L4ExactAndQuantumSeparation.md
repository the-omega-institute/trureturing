# The four-point real quartic Jung constant and its Schatten separation

## Abstract

Every four-site cloud in a finite-dimensional real ℓ₄ space has fourth-power radius at most 3/20 times its fourth-power diameter. Twelve coordinates suffice for equality. A six-dimensional complex Schatten-4 cloud attains the quartic ratio 85153/532832, which is strictly larger.

All radii are ambient. Pair and site costs are fourth powers of distances. A list may repeat sites, so the upper bound includes every nonempty cloud of at most four sites, including zero-diameter clouds. The proof follows C421, Section 7 and Appendix A.

**Theorem 1.1 (The quartic coordinate formula).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Distance.quarticDistance_eq_norm_pow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Distance.quarticDistance_eq_norm_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing formula for the real coordinate-space norm at exponent four turns the fourth power into the sum of fourth powers of the coordinate differences.

**Theorem 1.2 (Probability weights at a quartic center).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Center.exists_quartic_center_weights`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Center.exists_quartic_center_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A bounded sublevel of the maximum cost contains an ambient minimizer. The open set of strict coordinatewise upper bounds on achievable cost vectors is convex. Separate it from the constant vector of optimal cost. The resulting functional has nonnegative coefficients because the set is closed under positive coordinate increases.

Normalize the coefficients to sum to one. The total weighted slack is zero, so every positive coefficient is on a site of maximal cost. The weighted cost attains its minimum at the same center. Perturbing each coordinate yields the weighted cube balance.

**Theorem 1.3 (Quartic moments of four active residuals).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Upper.real_l4_upper_of_pairwise`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Upper.real_l4_upper_of_pairwise` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write F for the maximum site cost and P for the sum of squared weights. Expanding the weighted pair cost gives F plus three times the coordinate sum of the squared second moments. Summing the nonnegative Gram square at parameter 3/5 over off-diagonal pairs gives the lower bound (32 + 384P)F/59.

For a positive diameter power D, an assumed radius power above 3D/20 forces P < 29/100 by the pair bound (1 − P)D/2. Squared deviations from 1/4 then force each weight above 1/32. A vanishing diameter power makes all four sites identical.

Let pᵢ be the cube roots of the weights, q the cube root of 1/4, and vᵢ the squares of the scaled residuals pᵢAᵢ in one coordinate. Cube balance implies 2vᵢ ≤ ∑ⱼvⱼ. With S = ∑ᵢvᵢ and T = ∑ᵢ(pᵢ − q/2)vᵢ, this cap bounds the weighted quadratic term by 2qST, while (T + qS/2)² − 2qST is a square.

After summing coordinates, pᵢ⁴(pᵢ − q)² ≤ (μᵢ − 1/4)² gives a second-moment contribution of at least F/2. The pair cost is therefore at least 5F/2 and at most 3D/8, yielding 3D/20.

**Theorem 1.4 (The ordered-pair cloud in twelve coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Witness.exists_real_l4_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Witness.exists_real_l4_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At coordinate (j,k) with j ≠ k, site i is the indicator of i = j minus the indicator of i = k. Every site has six nonzero entries of magnitude one. A distinct pair differs by magnitude two at two entries and by magnitude one at eight entries, giving cost forty.

The four site cubes sum to zero in each coordinate. Applying the scalar quartic tangent inequality and summing over sites gives average cost at least six at every center. At zero all four costs equal six.

**Theorem 1.5 (The universal real four-point upper bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.real_l4_four_point_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.real_l4_four_point_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinate proof gives an ambient center whose fourth-power cost is at most 3/20 times the maximum pair cost. Monotonicity on nonnegative reals gives the ordinary norm bound with coefficient (3/20) to the one-fourth power.

**Theorem 1.6 (The exact four-point constant in twelve real coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.real_l4_twelve_four_point_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.real_l4_twelve_four_point_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A quartic Jung coefficient works for every four-site cloud in twelve coordinates exactly when it is at least 3/20. The ordered-pair cloud forces the ratio 6/40, and the universal upper bound applies in twelve coordinates.

**Theorem 1.7 (Elementary formulas for the fourth power).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.schatten4Pow_properties`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.schatten4Pow_properties` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace of the square of MᴴM is the squared Frobenius norm of MᴴM. For a Hermitian matrix the product MᴴM is M², so the cost is the real trace of M⁴.

**Theorem 1.8 (The Hermitian part is contractive).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.hermitianPart_properties`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.hermitianPart_properties` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write the matrix as H + iK with H and K Hermitian. The mean of AᴴA and AAᴴ is H² + K². Its real trace square bounds the real trace square of H² because the cross trace is a squared Frobenius norm. The parallelogram identity and cyclic trace bound the mean Gram matrix by the cost of A.

**Theorem 1.9 (The second variation of the Hermitian quartic trace).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.hermitian_quartic_second_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.hermitian_quartic_second_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At A = X − tZ, the second derivative is four times the squared Frobenius norm of AZ plus twice the squared Frobenius norm of AZ + ZA. Both squares are nonnegative.

**Theorem 1.10 (The Hermitian quartic trace tangent).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.hermitian_quartic_tangent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.hermitian_quartic_tangent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Convexity from the second variation bounds the cost at X − Z below by the cost at X minus four times the real trace of X³Z.

**Theorem 1.11 (The three-block Hermitian cloud).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Witness.schatten_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Witness.schatten_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the four even-product sign rows on three generators. In block ℓ, generator ℓ is (9/8) times the identity and the other generators are the two real Pauli matrices.

Each block of a site is cI + Y with c = ±9/8, trace Y = 0 and Y² = 2I. The cube terms average to zero. The site cost is 255459/2048. Distinct sign rows differ in two signs, giving one block of pair cost 128 and two with cost 32(1 + 6(9/8)² + (9/8)⁴).

The Hermitian-part projection can only decrease the quartic Schatten cost. At a Hermitian center the quartic trace tangent inequality, averaged over the four sites, cancels the linear term and gives the lower radius bound for all complex centers.

**Theorem 1.12 (The ambient Schatten-4 lower bound in dimension six).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.schatten4_six_four_point_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.schatten4_six_four_point_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The witness has diameter power 49953/64 and cost 255459/2048 at the zero center. Every complex ambient center has maximal cost at least that of zero, so the ratio is 85153/532832.

**Theorem 1.13 (Strict separation of the four-point Jung constants).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.schatten4_six_strict_real_l4_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.schatten4_six_strict_real_l4_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real quartic coefficient 3/20 works in every finite dimension and is attained in dimension twelve. Choosing any site as a center gives an admissible complex coefficient of one. The infimum of admissible complex coefficients is at least 85153/532832, strictly above 3/20.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.real_l4_four_point_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.real_l4_twelve_four_point_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.schatten4_six_four_point_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation.schatten4_six_strict_real_l4_separation`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Center.exists_quartic_center_weights`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Distance.quarticDistance_eq_norm_pow`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Upper.real_l4_upper_of_pairwise`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Witness.exists_real_l4_witness`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.hermitianPart_properties`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.hermitian_quartic_second_derivative`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.hermitian_quartic_tangent`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Trace.schatten4Pow_properties`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Witness.schatten_witness`
