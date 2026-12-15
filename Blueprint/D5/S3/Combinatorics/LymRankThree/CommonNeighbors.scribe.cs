using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.LymRankThree;

internal sealed class LymRankThreeCommonNeighborsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/LymRankThree/CommonNeighbors";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "A common-neighbor lower bound on the number of ordered triangles in a finite graph.",
            "unbounded-symbolic-proof"),
        H("Ordered triangles from common neighbors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ordered-triangle-bound"),
                DeclarationHandle.Create(Module + ".orderedTriangleCount_lower_bound"),
                H("Triangle count lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For any finite simple graph, let m be its vertex count, D its ordered edge count and U its"
                        + " ordered triangle count. With real arithmetic the bound is 2D² − m²D ≤ mU. An edge"
                        + " contributes twice to D and a triangle contributes six times to U.")),
                    Paragraph(Text(
                        "For every ordered edge (u,v), inclusion-exclusion bounds its common-neighbor count below"
                        + " by deg(u) + deg(v) − m. Summing and applying Cauchy–Schwarz to the degree sequence gives"
                        + " the bound. The inequality also holds for the empty graph."))),
                DescribeRole.Theorem))));
}
