using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralDiamondMarkedExteriorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Original diamond marks and all-length exterior reduction",
        H("Original diamond marks and all-length exterior reduction"), Blocks(
            Describe.Lean(DescribeId.Create("literal-exterior-word"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondMarkedExterior.actualNonemptySig"),
                H("Reduce the actual 24-flag tiles to a three-state word"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Certified port fibers for all signed states and the literal nine joins imply exact exterior signatures at every length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("original-owned-ribbon-queries"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondMarkedExterior.ownedMarkCountExact"),
                H("Preserve the original six raw mark probes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The folded exterior state preserves each original owned mark in the normalized serial closure. Physical forward and backward seam wires agree under the original sign normalization. Global flattening and the joint probability distribution are separate."))), DescribeRole.Theorem))));
}
