using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CFMPDisphenoidStiffnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nonregular disphenoid stiffness identities",
        H("Nonregular disphenoid stiffness identities"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-disphenoid-common-sine-numerator"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.common_sine_numerator"),
                H("One sine ratio for the three unequal opposite pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three cofactor ratios share the same exact discriminant factor. The formula applies throughout the nonregular antipodal cosine chamber."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-disphenoid-even-inverse"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.even_inverse_diagonal"),
                H("The opposite-even exact inverse reduces to polynomial identities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The diagonal product equals the common denominator; the separate off-diagonal identity vanishes. This avoids approximations and cube-wide curvature extrapolation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-disphenoid-even-minor"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.even_principal_minor"),
                H("Exact degeneration order of the local even minor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The local minor has one explicit cofactor factor and the even determinant has two. Analytic and actual carrier spectral conclusions remain written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cusp-gauge-opposite-sums"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.opposite_sums_iff_decoration"),
                H("Equal opposite sums are exactly the vertex-decoration kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six edge shifts are endpoint sums. Adjacent face triangles recover the same vertex parameter via the separate native face expression. The descent to five vertex classes is the written proof."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cusp-disjoint-cuts"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.two_cuts_disjoint"),
                H("Two positive polar cuts cannot cross in the projective cell"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The local inequalities isolate the exact edge threshold. The cut-point and Lorentz square endpoints supply the strictly hyperideal simplex construction on paper."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cusp-jacobi"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.generic_vertex_jacobi"),
                H("The angular minor is exactly linear in the vertex Gram diagonal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact adjugate identity, after normalizing Gram diagonals, gives the Jacobi vertex formula used in the local inversion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-cusp-angle-defect"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.angular_minor_factor"),
                H("The angle deficit gives an exact local sign equation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The angular minor factors at angle sum pi. Combining with the Gram minor and the positive hard Hessian gives a written 25-dimensional real-analytic chamber: nearby angles are realizable exactly when all five actual hyperbolic boundary areas are positive. Local gluing and inverse function theorem are not in Lean."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-interval-negative-vertex-minor"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.principal_three_negative"),
                H("Positive shared cosh data make every three-vertex principal minor negative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This algebraic step supports the verified signature calculation on the fixed actual carrier."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-interval-lorentz-cut-pairing"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.cut_point_pairing"),
                H("Polar cutting preserves the specified shared edge cosine"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized Lorentz pairing gives precisely the chosen edge cosine. Global face assembly is written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-interval-verified-contraction-budget"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.native_contraction_budget"),
                H("The exact interval norm bounds satisfy the contraction budget"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rational constants are checked in Lean. They come from the external outward integer replay and are not automatically supplied by this endpoint."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-interval-uniform-target-budget"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.native_uniform_perturbation_budget"),
                H("The same strict contraction budget allows independent cone perturbations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The displayed rational bounds leave room for every angle offset of absolute value at most one over twice ten to the tenth. Integration with the dyadic derivative and winding replay is written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-interval-residual-zero"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidStiffness.certified_residual_zero"),
                H("A strict contraction budget on a closed ball certifies a zero of the residual"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The proof consumes an injective preconditioner, an actual Lipschitz certificate on the closed ball, and the center displacement bound. The concrete interval-to-Lipschitz and global hyperbolic geometry steps for the fixed carrier remain written with exact replay."))), DescribeRole.Theorem))));
}
