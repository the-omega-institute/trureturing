using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class RationalCPRankFourConeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "RationalCPRankFourCone", H("Exact literal facet cone decomposition"), Blocks(
            Paragraph(Text("The actual thirty-two inequalities are not merely a relaxation. At a boundary facet three adjacent facet readers give nonnegative coordinates on its three generators. Subtracting a maximal multiple of the strictly interior rational origin reduces any point of the cone to this boundary.")),
            Describe.Lean(DescribeId.Create("ray-in-cone"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourCone.ray_in_cone"),
                H("Actual generating rays satisfy the cone"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each rational generator belongs to the cone defined by the literal facet rows."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("facet-reader-identity"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourCone.facet_reader_identity"),
                H("Real coordinate reconstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact rational reader identity is transported to the actual real coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("facet-decompose"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourCone.facet_decompose"),
                H("Boundary facet decomposition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every point on a facet with all inequalities nonnegative is a nonnegative combination of its three listed generators."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cone-actual-decompose"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPRankFourCone.cone_actual_decompose"),
                H("Full actual cone equals generated cone"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every point satisfying all literal facet inequalities has an explicit nonnegative generator representation."))), DescribeRole.Theorem))));
}
