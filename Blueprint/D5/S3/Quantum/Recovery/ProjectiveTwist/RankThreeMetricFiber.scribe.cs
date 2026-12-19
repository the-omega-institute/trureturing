using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class RankThreeMetricFiberDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Determinant roots on the prescribed intensity line",
        H("Determinant roots on the prescribed intensity line"), Blocks(
            Describe.Lean(DescribeId.Create("rank-three-metric-fiber"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.exact_rank_three_metric_fiber"),
                H("The actual intensity line has zero, one, or two positive determinant roots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("After the anchor is transported to the first coordinate, its prescribed intensity normalizes the top-left Hermitian entry to one. Start from an intensity-preserving affine line with nonzero direction. A second distinct source ray forces the off-diagonal direction to be nonzero. The determinant is then a strictly concave quadratic with an explicit center and maximum. The known positive determinant cuts this line in zero, one or two explicitly located metrics. At each root the matrix is positive on every nonzero spinor, and all original intensities remain fixed. Each point has normalized first diagonal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exhaustive-metric-fiber"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.fullMetricFiberEquiv"),
                H("An exhaustive intensity parametrization gives the full determinant fiber"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If every solution to the prescribed intensity equations lies on the supplied line, the affine map from its determinant roots is a bijection to the full intensity-and-determinant fiber with normalized first diagonal."))), DescribeRole.Definition))));
}
