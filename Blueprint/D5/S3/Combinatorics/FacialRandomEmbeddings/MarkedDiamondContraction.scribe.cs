using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class MarkedDiamondContractionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two directed seam channels contract colored oriented products and detect the literal owned ribbon marks.",
        H("Directed color contractions for marked diamond ribbons"),
        Blocks(
            Describe.Lean(DescribeId.Create("directed-seam-coloring"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkedDiamondContraction.oriented_partition"),
                H("Contract the directed color channels"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each incoming exposed flag and its return corner contributes a separate directed channel. The global coloring is invariant under the corner-after-band permutation, not under the individual involutions. Arbitrary local predicates allow color pins on actual flags."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("owned-ribbon-mark"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkedDiamondContraction.ribbon_mark_tensor"),
                H("Detect the literal owned ribbon"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pin the two mark flags to different binary colors. The resulting contraction vanishes precisely when the two flags are in the same oriented cycle. In the signed chart the outgoing band's mark is on the unrelabelled right flags even when the seam transports labels by a swap."))),
                DescribeRole.Theorem),
            Paragraph(Text("For a fixed sign word, with O oriented cycles, the unmarked d-color count is d to the power O. When two marked flags are in different cycles their distinct prescribed colors leave O minus 2 free cycles. Independent color replicas can probe several good marks simultaneously without creating spurious color conflicts. The arbitrary-weight coefficient extraction, free rotation gauge reduction and sampler normalization are written follow-ups, not Lean declarations in this draft.")))));
}
