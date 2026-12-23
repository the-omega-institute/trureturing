using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralDiamondConnectorTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact three-state connector transfer for literal directed diamond necklaces",
        H("Exact three-state connector transfer for literal directed diamond necklaces"),
        Blocks(
            Describe.Lean(DescribeId.Create("literal-return-trichotomy"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer.normalized_return"),
                H("The four literal exit labels"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On each of the 64 physical tile states, incoming and outgoing raw ports are related by one of three explicit permutations. The statement uses the original open tile classes and normalizes both directions of the right twist."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("all-length-connector-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondConnectorTransfer.connector_cycle_count"),
                H("The closed connector count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal eight-entry graphs for two joined return states furnish exact directed traces and component certificates. The list induction counts connector cycles exactly: two per cap if a cap occurs, otherwise four or two according to through-swap parity. Internal tile cycles are excluded. This does not yet assert the physical whole-necklace composition theorem or the sampler PGF."))),
                DescribeRole.Theorem))));
}
