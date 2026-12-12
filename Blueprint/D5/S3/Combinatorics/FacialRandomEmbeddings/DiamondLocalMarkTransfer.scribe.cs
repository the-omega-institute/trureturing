using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class DiamondLocalMarkTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed diamond flag transfer",
        H("The signed diamond flag transfer"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-literal-mark-transfer-inventories"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.literal_local_transfer_inventories"),
                H("The actual four-port signed flags produce five mark inventories"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact first-return and orbit calculations give the through, even, odd, cap and lone-cap histograms. The source does not assume the coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-literal-transfer-splice"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.literal_splice"),
                H("Joining literal port matchings has an absorbing cap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual eight-port splice returns a cap unless both inputs are through; otherwise the parity is the xor of the three transports. The graph-to-global inventory assembly remains written."))), DescribeRole.Theorem))));
}
