using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class ExchangeableCapExtensionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact exchangeability range for the capped diamond sector",
        H("Exact exchangeability range for the capped diamond sector"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-cap-literal-fiber"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.fiber_is_literal_sum"),
                H("Suffix marginalization sums every labelled suffix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The suffix list retains multiplicities, and iterating the fiber preserves total mass."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-cap-max-extension"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/ExchangeableCapExtension.max_extension"),
                H("Sharp extension length for the deficit-ten cap law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For at least three observed sites, absence of triple-mark mass forces all extension weights above two marks to vanish. The resulting triangular marginal equations give the exact maximum length. The physical sampler attachment is separate."))), DescribeRole.Theorem))));
}
