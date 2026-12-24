using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class DiagonalPartnersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/DiagonalPartners.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The partner constraints permit at most one nonfull diagonal position.",
        H("Distinct diagonal partners"),
        Blocks(
            Describe.Lean(DescribeId.Create("diagonal-partner-bound"),
                DeclarationHandle.Create(Prefix + "diagonal_partner_bound"),
                H("Avoiding the single possible gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For two nonfull indices, choose an occupied cross position to identify the row "
                    + "and column labels. Two full indices give disjoint pairs of further positions, "
                    + "so at least one pair avoids the gap. The common label then belongs to both "
                    + "partners of that full index. They already share a different light point, "
                    + "contradicting their intersection bound."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching"))]));
}
