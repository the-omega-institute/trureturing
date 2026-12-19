using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class DiamondLocalMarkTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed diamond flag transfer",
        H("The signed diamond flag transfer"), Blocks(
            Paragraph(Text("The existing frozen literal inventory and connector laws give the five local histograms, the cap-absorbing composition and the through parity. The covariance calculation consumes these local counts.")),
            Describe.Lean(DescribeId.Create("diamond-seam-mark-chain-cap"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.seam_marked_iff_chain_caps"),
                H("A seam is marked exactly when its cut chain caps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The closed four-port first-return map has the marked-seam orbit criterion precisely in the absorbing cap state; the assertion holds for both connector bits. The whole-graph compression is the written step."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-literal-mark-word-means"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.literal_mark_word_means"),
                H("The five first moments are read directly from the local flag words"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original flag inventory gives conditional means 63/23, 20/23, 45/23, 1, and 43/18 respectively."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-transfer-pair-covariance-formula"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.transfer_pair_covariance_formula"),
                H("Distinct block marks have an explicit covariance in the transfer model"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For n at least two, put u=(23/32)^(n-1). The covariance is u times (1363/1472-(81/256)u). The no-cap sector has one shared fair parity, and the one-cap correction changes a factor only when the cap is at an observed position. Identification with full physical orbits at all n is the written part, not assumed to be kernel-checked."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-transfer-pair-covariance-positive"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.transfer_pair_covariance_positive"),
                H("The unconditioned pair covariance is strictly positive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact rational transfer-model formula has positive prefactor and bracket. Its distinct-block covariance interpretation requires n at least two; its all-n physical orbit attachment remains written."))), DescribeRole.Theorem))));
}
