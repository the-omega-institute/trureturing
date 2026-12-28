using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPDisphenoidFullTurnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPDisphenoidFullTurn", H("Exact literal 6/12 disphenoid full-turn root"), Blocks(
            Describe.Lean(DescribeId.Create("low-raw"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidFullTurn.low_raw"),
                H("Exact low opposite cosine"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the explicit shared cosh pair of seven quarters and three square root three quarters, the low-valence selected raw cosine is exactly one half."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("high-raw"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidFullTurn.high_raw"),
                H("Exact high opposite cosine"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The corresponding original high-valence selected raw cosine is exactly square root three divided by two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("local-root-delta"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidFullTurn.local_root_delta"),
                H("Exact positive original Gram root"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In every opposite-pair orientation of the explicit 6/12 local root, the original Gram determinant defect is exactly 11979 divided by 256."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("local-angle-exact"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidFullTurn.local_angle_exact"),
                H("Exact local arccosine values"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal original arccosine angle is pi divided by three or pi divided by six according to its opposite-valence slot."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-root-genuine"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidFullTurn.actual_root_genuine"),
                H("Actual literal cell determinant identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the stated literal degree pattern, every original local Gram has the exact positive root defect, retaining the actual quotient-owner coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-full-turn"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidFullTurn.actual_full_turn"),
                H("Exact actual quotient full-turn owner sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite literal face pairing satisfying the 6/12 opposite-valence pattern, the shared angle assignment gives exactly two pi on every actual quotient owner. The geometric lateral-face realization and quantitative open target ball are separate written arguments."))), DescribeRole.Theorem))));
}
