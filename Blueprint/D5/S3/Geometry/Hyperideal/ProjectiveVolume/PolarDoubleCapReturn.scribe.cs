using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class PolarDoubleCapReturnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual perpendicular polar cap reflections and their pure longitudinal return.",
        H("Actual perpendicular polar cap reflections and their pure longitudinal return"),
        Blocks(
            Describe.Lean(DescribeId.Create("perpendicular-cap"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.perpendicular_cap_unique"),
                H("Either oriented unit normal to the perpendicular cap gives the same reflection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the existing split null coordinate model, a unit spacelike normal with zero screen coordinates and orthogonal to the marked axis point at nonzero a gives the explicit cap reflection (a²v,u/a²,y,z)."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-cap-return"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.two_geometric_caps_force_longitude"),
                H("The two actual cap reflections compose to a pure null boost"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonzero endpoint parameters a,b and supplied perpendicular unit cap normals, the ordered actual reflections scale the two null coordinates by (b/a)² and its reciprocal and fix both screen coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rapidity"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.double_cap_rapidity"),
                H("The actual ordered seam changes rapidity by twice the signed axial endpoint separation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive endpoint parameters the cap pair is an ordered null-ray seam in the existing Lorentz carrier. At every point with positive null coordinates its axial logarithmic coordinate changes by 2 log(b/a). The screen coordinates are fixed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("screen-commutes"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cap_pair_commutes"),
                H("The actual double cap word commutes with any screen-only map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pure longitudinal double-cap map commutes with every supplied screen map whose output depends only on the two original screen coordinates and leaves both null coordinates fixed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-cayley"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.actual_cayley_cap_pair"),
                H("The actual cap pair fixes the Cayley block normalization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With positive endpoints, nonzero conversion x, and the same two actual cap normals, the Cayley block on T,q reproduces the double-cap map on the null coordinates T+xq and T−xq. The parameter satisfies xL=tanh(log(b/a))."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("timelike-corridor"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.fixed_screen_corridor_timelike"),
                H("The homogeneous same-offset corridor remains timelike"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The linear crossing between two positive axis endpoints at a fixed screen vector of squared norm less than one has negative Lorentz square for every interpolation parameter in [0,1]."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-corridor-cut"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.normalized_corridor"),
                H("Normalized future unit corridor preserves every certified signed cut"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With the positive endpoint and screen-radius conditions of the homogeneous corridor, divide its coordinates by the positive square root of the negative Lorentz square. This gives a future unit point and preserves all strict signed cut inequalities supplied at both homogeneous endpoints. Attaching the normal and endpoint data to the full carrier remains a separate task."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Conditional marked-edge distance and calibration"), Blocks(
                Paragraph(Text(
                    "In Wenlin Zhang’s written application (#42145), work on the corrected positive finite tetrahedral carrier. "
                    + "Suppose one Lorentz frame for the same marked edge identifies its ordered future unit truncation feet with `axis(a) = (a,a⁻¹,0,0)` and `axis(b)`, where `a,b > 0`. "
                    + "At each foot supply a unit spacelike polar normal in the axis plane, orthogonal to that foot, with the sign for the chosen cap side. "
                    + "The two screen coordinates of each normal therefore vanish. Either normal orientation gives the same reflection by `perpendicular_cap_unique`. "
                    + "[Zhang’s original written scope](https://github.com/the-omega-institute/trureturing/blob/f032625c9c088f0ebad63e8aa183e490880f94bf/Blueprint/D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.scribe.cs#L9-L28)")),
                Paragraph(Text(
                    "In curvature −1 the marked length `ℓ` is the hyperbolic distance between these feet. "
                    + "The standard Lorentz coordinates `(y,z,(u−v)/2,(u+v)/2)` give a pairing equal to half of `IdealAxialHolonomy.lorentz`, which is Zhang’s `dot2`. "
                    + "The images of `axis(a)` and `axis(b)` have Lorentz square −1 and positive time coordinate. Applying `LengthGramMetricSegments.project` to them, `lift_of_coordinates` recovers those vectors and `lift_cosh` gives `cosh ℓ = −lorentz(axis(a),axis(b))/2`. "
                    + "Zhang’s `distance_readout` evaluates this to `(b/a + a/b)/2 = cosh(log(b/a))`. His `opposite_poles_same_cosh` gives the same negative half-pairing on the oppositely oriented canonical poles `normal(a) = (a,−a⁻¹,0,0)` and `−normal(b)`. "
                    + "By evenness of cosh and its strict increase on nonnegative arguments, `ℓ = |log(b/a)|`. "
                    + "[Metric lift](../LengthGramMetricSegments.md) · [Original distance and pole identities](https://github.com/the-omega-institute/trureturing/blob/f032625c9c088f0ebad63e8aa183e490880f94bf/D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.lean#L138-L151)")),
                Paragraph(Text(
                    "The cap at `b` acts after the cap at `a`. The resulting `doubleCapSeam` scales the null coordinates by `(b/a)²` and `(a/b)²` and fixes the transverse screen pointwise. "
                    + "For positive null coordinates `double_cap_rapidity` gives the signed shift `2 log(b/a)`, hence `2ℓ` for `b > a`, `−2ℓ` for `b < a`, and zero for coincident endpoints. "
                    + "If the geometric old-face turn is represented in this same frame by a screen-only map, `actual_cap_pair_commutes` gives its commutation with the cap word.")),
                Paragraph(Text(
                    "The written geometry takes a pointwise polar double, with each cap crossing developed by its opposite-side reflection. "
                    + "In one corrected corner sector, assume the nonincident cuts are strict along the marked segment and choose one small nonzero screen offset `(y₀,z₀)` pointing strictly into both incident old walls, with `y₀²+z₀² < 1`. "
                    + "The homogeneous path is `C(t) = ((1−t)a+tb,(1−t)/a+t/b,y₀,z₀)` for `0 ≤ t ≤ 1`. The offset leaves the endpoint cap equations `u=a²v` and `u=b²v` intact at their respective ends. "
                    + "The sector placement must certify the literal endpoint cap equalities, the inward cap sides in the interior, the strict wall cuts and the incidence and order of the two crossings. "
                    + "For each supplied normal `N` oriented with the strict cut `lorentz(C,N) < 0`, endpoint certificates at `C(0)` and `C(1)` feed `normalized_corridor`. "
                    + "It yields the future unit point on the same ray with all those cuts still strict. The common offset is in the homogeneous path, and the cap equalities and interior sides use their own geometric identification. "
                    + "[Original fixed-sector and pointwise doubling argument](https://github.com/the-omega-institute/trureturing/blob/f032625c9c088f0ebad63e8aa183e490880f94bf/Blueprint/D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.scribe.cs#L14-L23)")),
                Paragraph(Text(
                    "For the finite-angle model, `actual_cayley_cap_pair` uses a nonzero conversion `x` and the null coordinates `T+xq` and `T−xq`. "
                    + "It identifies the cap word with `block x L T q` on that pair and gives `xL = tanh(log(b/a))`. "
                    + "In Zhang’s corrected nearby model (#42076), `boostCore` acts on `T=u+sv` and `q=y−z` in the model’s `Light` coordinates and fixes `u−sv` and `y+z`. "
                    + "For `x²=2s`, the two diagonal coefficients of `longitudinal` on `(T,q)` are `(1+x²L²)/(1−x²L²)`. The coefficients of `q` in the new `T` and of `T` in the new `q` are respectively `x²·2L/(1−x²L²)` and `2L/(1−x²L²)`, as in `block`. The denominator is positive for the cap calibration because `|xL| < 1`. "
                    + "If the physical frame, cap order and orientation match this chart and its owner-angle convention gives `x=tan(θ̄/2) ≠ 0`, where `θ̄` is the mean owner angle, increasing endpoint order gives `L=tanh(ℓ)/tan(θ̄/2)`. Reversing the order at fixed `x` reverses its sign. "
                    + "The joint marked cusp limit of the nearby model takes `(s,L) → (0,2)`. Using that limit on the carrier requires a matching positive-angle family with `L → 2` under the length and angle calibration. "
                    + "[Corrected block at the sequel revision](https://github.com/the-omega-institute/trureturing/blob/3328b3a38c627d99480df9726b35db1e69c830d9/D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.lean#L307-L315) · "
                    + "[Joint marked limit](https://github.com/the-omega-institute/trureturing/blob/3328b3a38c627d99480df9726b35db1e69c830d9/D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.lean#L378-L385)")),
                Paragraph(Text(
                    "The delivered carrier result `physical_corrected_zero_with_face_transport` supplies one common length-cosh vector for the corrected full turns, positive owner angles and face transport. "
                    + "`actual_endpoint_fibers` supplies the labelled endpoint classes. It remains open to place the actual ordered feet and signed normals in the same frame, match the physical owner cosh to the metric pairing, certify the common sector and pointwise crossing, and identify the old-face word and positive-angle gauge there. "
                    + "The zero-angle marked application is documented separately. The global developing atlas and general CFMP are outside the written application’s scope. "
                    + "[Common carrier data](../PhysicalCap/CFMPPhysicalCarrierTransport.md) · [Labelled endpoint fibers](LiteralCarrierEdgeStars.md) · [Zero-angle marked application](ZeroAngleCuspAnnulus.md)")),
                Paragraph(Text(
                    "Wenlin Zhang (`AlyciaBHZ`) supplied the original written marked application and the distance and opposite-pole identities in #42145, and the corrected longitudinal block and joint marked limit in #42076. "
                    + "Loning’s delivered variant in #45703 supplies the typed cap-pair reflection and signed rapidity, screen commutation, Cayley calibration, and timelike and normalized corridor results used here. "
                    + "Zhang reports an exact Fraction replay of 25 owner cycles and 960 slots across four panels, comprising 3,840 cap words, 15,360 basis columns and 7,680 old-face commutators. The replay inputs and results are unverified here. "
                    + "[Zhang’s replay report](https://github.com/the-omega-institute/trureturing/pull/42145) · "
                    + "[Delivered variant at merge](https://github.com/the-omega-institute/trureturing/blob/7bbbb6e2cc659747dbc0bc4eca8f072f381cba41/D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn.lean)")))))));
}
