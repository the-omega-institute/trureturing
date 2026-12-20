using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class LiteralDiamondTopEdgeSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact upper-edge support for the literal diamond cap sectors",
        H("Exact upper-edge support for the literal diamond cap sectors"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-upper-lone"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondTopEdgeSupport.exact_lone_positive"),
                H("The correlated single-cap sector starts at deficit three"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal weighted convolution retains the one-cap endpoint correlation; positivity is certified by a through word and a corrected cap."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-upper-multi"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondTopEdgeSupport.exact_multi_positive"),
                H("The multicap sector has two exact holes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two additive caps first cost ten. Deficits eleven and twelve are impossible in this sector, and every deficit starting at thirteen in the upper window has a residue witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-upper-top"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondTopEdgeSupport.physical_top_count"),
                H("The top multiplicity is exactly ten times the rooted through multiplicity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A deficit-three cap owns the entire deviation, leaving only the eight deficit-zero through choices at each other position."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-upper-walk"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondTopEdgeSupport.walk_deficit_bound"),
                H("Only a deficit-five through tile can shorten a through run"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Relative to twelve repeated incidences per through tile, the shortening is bounded by six fifths of the total deficit under the stated local length properties."))), DescribeRole.Theorem))));
}
