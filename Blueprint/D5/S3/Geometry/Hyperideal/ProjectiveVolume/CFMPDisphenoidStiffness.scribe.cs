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
                Blocks(Paragraph(Text("The angular minor factors at angle sum pi. Combining with the Gram minor and the positive hard Hessian gives a written 25-dimensional real-analytic chamber: nearby angles are realizable exactly when all five actual hyperbolic boundary areas are positive. Local gluing and inverse function theorem are not in Lean."))), DescribeRole.Theorem))));
}
