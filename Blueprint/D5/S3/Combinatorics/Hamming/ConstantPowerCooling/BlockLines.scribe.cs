using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class BlockLinesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BlockLines.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Affine blocks and labeled lines.",
        H("Counting common points"),
        Blocks(
            Describe.Lean(DescribeId.Create("block-lines"),
                DeclarationHandle.Create(Prefix + "block_lines"),
                H("Fourteen lines from each pair of groups"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume simultaneous affine coordinates with nonzero block slopes and offset sets of the Fano sizes. Each column and pair of offsets labels a line. A common point determines a unique such label, so line multiplicity equals the intersection size at each coordinate pair. If all cross-group intersections have size two, the lines form weighted double covers and the slope products agree up to sign."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SignedProducts"))]));
}
