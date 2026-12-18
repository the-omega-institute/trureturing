# Strict full-turn lower bounds in true face order

## Abstract

Exact rational winding of literal physical face-row words

**Theorem 1.1 (Verify the real face-row direction table at exact corners).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_winding_corner_checks`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_winding_corner_checks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two transverse rows refer to the actual faces containing the target edge. All 26 exact signed corner tables use rational directions rather than decimal angles.

**Theorem 1.2 (Apply the winding certificate to every original owner row).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.literal_physical_prefix_angles`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.literal_physical_prefix_angles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original connected carrier's own occurrence rows are converted to face order. Each certified finite prefix strictly exceeds a full turn. The geometric full-box lifting and co-volume gluing are separate from this declaration.

**Theorem 1.3 (Turn the rational corner tests into actual sector-angle bounds).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_sector_angle_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_sector_angle_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each certified face-row word and each choice of side lengths within its physical box, the exact integer tests imply the rational direction angle is a lower bound on the actual normalized face-row angle. The conversion preserves signs and the powers of twenty, then consumes the real corner-box theorem. The shared co-volume minimization and topological gluing remain written.

**Theorem 1.4 (A certified physical prefix makes the full owner angle exceed a full turn).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_owner_full_turn`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_owner_full_turn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any occurrence row of the original 160-tetrahedron pairing. Under the physical upper-cap equality and side-box hypotheses, use one raw length per actual owner key. The finite lookup certificate gives the real corner bounds on this very prefix, and this actual prefix angle sum is strictly greater than twice pi. The omitted suffix consists only of nonnegative angles, so the full owner sum also strictly exceeds twice pi. No co-volume minimum or metric-face gluing is asserted by the Lean declaration.

## Sharp two-sided weighted cutoff allocation

Wenlin Zhang (AlyciaBHZ) derived the cutoff allocation in source commit 63d9aa4bd5c8334201e731a9b492818568deb351. The original Lean proof and its two Blueprint entries, for the attained budget and the four-ratio normalization, are at head 55ffaac1741932cc8492fb109a102909f77dbc6d. All six original scalar statements were checked in Lean as transient exact applications of Mathlib at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. This section records the application in prose. https://github.com/the-omega-institute/trureturing/pull/41627 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7506153984 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7835150507

Take a finite set s in any index type, with values in an arbitrary linearly ordered field. For every i in s assume wᵢ ≥ 0 and loᵢ ≤ hiᵢ. Write L = Σₛ wᵢ loᵢ and U = Σₛ wᵢ hiᵢ. A vector on the whole index type, constrained by loᵢ ≤ qᵢ ≤ hiᵢ only on s, attains Σₛ wᵢ qᵢ = Y exactly when L ≤ Y ≤ U. The weighted sum is a linear map built from LinearMap.proj. The box contains the segment from lo to hi by convex_pi, convex_Icc and Convex.segment_subset. The segment maps onto the scalar interval by image_segment and segment_eq_Icc. Finset.sum_le_sum gives the bounds for the whole box.

For L < U, the common affine parameter t = (Y − L)/(U − L) gives qᵢ = loᵢ + t(hiᵢ − loᵢ). This follows from lineMap_mem_segment and AffineMap.apply_lineMap. When L = U, q = lo attains the only possible target. Zero weights and collapsed intervals are allowed. When s is empty the criterion becomes Y = 0.

For any target Y, a positive squared budget m and nonnegative weights wᵢ and aspects ρᵢ on s, require ρᵢ²/m ≤ qᵢ ≤ m and Σₛ wᵢ qᵢ = Y. Set X = Σₛ wᵢ and B = Σₛ wᵢ ρᵢ². Feasibility is equivalent to ρᵢ ≤ m for every i in s, B ≤ Ym, and Y ≤ mX. The coordinatewise test uses sq_le_sq₀ and div_le_iff₀ and includes coordinates with zero weight. Zero aspects are allowed. The interval endpoints give the two independent target bounds after distributing finite sums.

If Y > 0, X > 0 and an upper bound rmax for all ρᵢ is attained on s, the feasible budgets are exactly the closed upper ray starting at max(rmax, Y/X, B/Y). Positivity of Y/X makes its endpoint a positive budget. The attained aspect and the two inequalities give the lower bounds by max_le_iff and div_le_iff₀. The same inequalities suffice at the endpoint, with attainment expressed by isLeast_Ici.

For m ≥ 0, nonnegative weights and aspects, and ρᵢ ≤ m throughout s, the finite sum comparison gives B ≤ m Σₛ wᵢρᵢ. Thus Y ≥ Σₛ wᵢρᵢ implies B ≤ Ym. The comparison uses nonnegative multiplication in each coordinate and Finset.sum_le_sum. For radial factors with 0 ≤ A ≤ 1 ≤ B, le_mul_of_one_le_right and mul_le_of_le_one_left give A ≤ AB ≤ B.

For α > 0 and a raw squared scale q > 0, the four squared comparisons q, 1/q, α²/q and q/α² have maximum max(q/min(1,α)², max(1,α)²/q). Positive-denominator division preserves the order of the numerators, while positive-numerator division reverses the order of the denominators. For α ≥ 1 the controlling terms are q and α²/q. For α ≤ 1 they are q/α² and 1/q, including agreement at α = 1. With c = min(1,α), ρ = max(1,α)/c and q′ = q/c², the budget becomes max(q′, ρ²/q′), and zq becomes (zc²)q′.

The written application uses the corrected fixed carrier of 160 tetrahedra. Its marked drilled double has 25 rectangular cusps, one for each physical owner. A degree-d owner has marked translations (d,0) and (0,2), and the limit has volume 320 times the regular ideal octahedron volume. The written construction pairs the 960 ordered corner occurrences along the old faces, where preservation of the ordered polar endpoints gives the horizontal translation. Doubling along the polar faces gives height two and preserves the marked meridian. https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7481579688

Work in curvature −1 units, with cone angles in radians and volumes in the corresponding cubic length units. On the disjoint embedded Fermi tubes of the sufficiently small positive anisotropic cone family, cut each owner independently. For an owner of degree d, write Θ for its total cone angle, ℓ for the physical edge length before doubling and r > 0 for the distance of the cut from that axis. The doubled cone periods are M = Θ sinh r on the meridian and N = 2ℓ cosh r on the longitude. An ideal cut with meridian length u > 0 has longitude (2/d)u. Set α = N/((2/d)M), q = (u/M)² and z = M²/d. The cone-to-ideal length factors are √q and √q/α. The ideal cusp tail has half its boundary area, hence volume u²/d = zq = wq′ with w = zc². Equal boundary areas give q = α and q′ = α/c² = ρ. https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7481579688 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7494428962

The scalar calculation allows any positive ideal tail target Y. Matching retained volumes sets Y = V_drilled − V_cone,retained, where V_drilled is the uncut drilled double and V_cone,retained is the doubled cone volume after removing the chosen tubes. The area-matched ideal tail sum is Σₑ wₑρₑ. On the cited area-cut range the retained cone core is strictly smaller than the area-matched ideal core, so Y > Σₑ wₑρₑ. Taking m = maxₑ ρₑ in the high-target bound shows B/Y ≤ maxₑ ρₑ. https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7505548342 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7506153984

For a sufficient range for this strict sign, fix η > 0 sufficiently small and take independent cuts 1 ≤ rₑ ≤ arsinh(η/Θₑ) in the embedded tubes. If Δ is the uncut volume deficit of the cone double, subtracting each half-area ideal tail from its cone tube volume gives Y − Σₑ wₑρₑ = Δ − ½ Σₑ Θₑℓₑ + ½ Σₑ Θₑℓₑ exp(−2rₑ). Here the cone tube volume is Θₑℓₑ sinh² rₑ and the half-area tail is Θₑℓₑ sinh rₑ cosh rₑ. The uniform small-angle length expansion and doubled Schläfli deficit give Δ − ½ Σₑ Θₑℓₑ = O(‖Θ‖∞⁴). For 0 < Θₑ ≤ η the radius bound gives exp(−2rₑ) ≥ Θₑ²/(9η²). The positive sum is of order Σₑ Θₑ² exp(−2rₑ)/dₑ and dominates the error for sufficiently small fixed η, even along independent angle rates. https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7488201874 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7494428962 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7505548342

Use ideal signed distance y increasing toward the retained core, with meridian u exp(y) and y = 0 at the ideal cut. The cone radius r increases toward its retained core. Along a latitude-preserving map with marked torus coordinates fixed, let a = p/ρ and b = p, with p = √q′ evaluated at the paired slices and a ≤ b the two cone-to-ideal factors. With unit-period torus coordinates the volume densities are MN per unit r and (2/d)u² exp(2y) per unit y. Exact local volume matching gives dr/dy = ab in the ideal-to-cone direction, or dy/dr = 1/(ab) in the cone-to-ideal direction. For 1 ≤ p ≤ ρ, a ≤ ab ≤ b, so the radial length factor and its inverse fit the tangential distortion bound. https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7494428962 https://github.com/the-omega-institute/trureturing/blob/63d9aa4bd5c8334201e731a9b492818568deb351/D5/S3/Geometry/Hyperideal/PhysicalCap/VolumeCutAllocation.lean#L114

Zhang reports written switches at p > ρ and 0 < p < 1. The public registration gives the thresholds. The original replacement formulas and their interpolation into the global collar remain unverified. A written local reconstruction starts at the chosen cone cut r(0) and solves dr/dy = max(a, min(ab, b)). For p > ρ the product exceeds b and the replacement is b = p, giving dy/dr = 1/p. For 0 < p < 1 the product is below a and the replacement is a = p/ρ, giving dy/dr = ρ/p. The rules agree with the product at both switch points. The right-hand side is positive and locally Lipschitz for r > 0, so the inverse map exists on a short collar in the embedded range. https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7506153984 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7835150507

At each paired slice the inverse radial factor lies in [a,b], so the squared distortion is max(b²,1/a²) = max(q′,ρ²/q′). At a feasible cut this is at most m. For a fixed bounded cutoff budget the short collar can use any fixed bound strictly above √m by continuity of the factors. Exact volume in the reconstruction is imposed by the chosen removed-tail sum at the cut. The local map preserves volume density on the product branch. The earlier seam construction uses equal principal Grams on paired faces and agreement of cut graphs on tube seams. These are written quotient and collar ingredients. End-to-end prescribed-cut metric gluing, full geometric observation binding and general CFMP remain open. https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7488201874 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7494428962 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7506153984

Zhang reports 68,061 independent exact rational controls for arbitrary-target allocation. The separate area-cut result reports 25,601 shape checks, 1,600 tail checks and 485 actual carrier quartic and cut checks. These are historical counts for the respective scalar and carrier calculations. https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7505548342 https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7506153984

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.literal_physical_prefix_angles`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_owner_full_turn`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_sector_angle_lower`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalWinding.physical_winding_corner_checks`
- Dependency: [D5/S3/Geometry/Hyperideal/CFMPRationalAngleWinding](../CFMPRationalAngleWinding.md)
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCorner](CFMPPhysicalCorner.md)
