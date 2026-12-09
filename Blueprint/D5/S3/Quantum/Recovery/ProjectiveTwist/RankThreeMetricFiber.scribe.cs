using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class RankThreeMetricFiberDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact positive metric fiber for rank-three recovery intensities",
        H("Exact positive metric fiber for rank-three recovery intensities"), Blocks(
            Describe.Lean(DescribeId.Create("rank-three-metric-fiber"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.exact_rank_three_metric_fiber"),
                H("The actual intensity line has zero, one, or two positive determinant roots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("After the anchor is transported to the first coordinate, its prescribed intensity normalizes the top-left Hermitian entry to one. Start from a consistent affine rank-three intensity solution and a nonzero direction preserving the source intensities. A second distinct source ray forces the off-diagonal direction to be nonzero. The determinant is then a strictly concave quadratic with an explicit center and maximum. The known positive determinant cuts this line in zero, one or two explicitly located metrics. At each root the matrix is positive on every nonzero spinor, and all original intensities remain fixed. This classifies the intensity and determinant stage, not the phase matching, norming or general resource recovery problem."))), DescribeRole.Theorem))));
}
