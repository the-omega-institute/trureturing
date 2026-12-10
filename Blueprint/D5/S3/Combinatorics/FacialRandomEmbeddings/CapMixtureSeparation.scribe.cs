using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class CapMixtureSeparationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The deficit-ten physical cap law is separated from coin mixtures at order one over m",
        H("The deficit-ten physical cap law is separated from coin mixtures at order one over m"), Blocks(
            Describe.Lean(DescribeId.Create("capped-coin-mixture-third-lower-bound"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.third_lower_bound"),
                H("The anchored third-moment separator is sharp"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonnegativity of x(x−b/a)^2 forces the lower bound b squared over a; a two-point mixture attains it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("capped-block-coin-gap"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.block_margin"),
                H("Three disjoint cap blocks force an inverse-linear error"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The declared first and second block probabilities are exact inclusion-exclusion of the capped physical table and the third block probability is zero. The event-to-TV attachment and measure formulation are written. The all-zero coin gives the matching inverse-linear upper rate."))), DescribeRole.Theorem))));
}
