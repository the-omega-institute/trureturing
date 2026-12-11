using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class FiniteCapUrnProjectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite urn projection for the diamond cap law",
        H("Finite urn projection for the diamond cap law"), Blocks(
            Describe.Lean(DescribeId.Create("finite-cap-urn-projection-bound"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCapUrnProjection.finite_urn_projection_bound"),
                H("Literal urn counts give a common total-variation witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two adjacent hypergeometric ratios bound the probability of three caps against the one- and two-cap counts in every ambient urn. The same inequality holds for mixtures."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-cap-urn-projection-attained"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCapUrnProjection.projection_attained"),
                H("Matching zero and one reaches the bound on the exposed face"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The algebra exposes the exact equality mechanism. The attachment of the original sampler and the construction of the unique three-row urn mixture are written mathematics."))), DescribeRole.Theorem))));
}
