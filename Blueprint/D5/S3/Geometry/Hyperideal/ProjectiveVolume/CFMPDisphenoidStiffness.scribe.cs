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
                Blocks(Paragraph(Text("The local minor has one explicit cofactor factor and the even determinant has two. Analytic and actual carrier spectral conclusions remain written."))), DescribeRole.Theorem))));
}
