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
                Blocks(Paragraph(Text("The actual eight-port splice returns a cap unless both inputs are through; otherwise the parity is the xor of the three transports. The graph-to-global inventory assembly remains written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-seam-mark-chain-cap"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.seam_marked_iff_chain_caps"),
                H("A seam is marked exactly when its cut chain caps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The closed four-port first-return map has the marked-seam orbit criterion precisely in the absorbing cap state; the assertion holds for both connector bits. The whole-graph compression is the written step."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-transfer-all-through-xor"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.chain_all_through_xor"),
                H("Every all-through chain has xor transport"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite literal-mode splicing induces this arbitrary-length recurrence without enumerating sign words."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-literal-mark-word-means"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.literal_mark_word_means"),
                H("The five first moments are read directly from the local flag words"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Kernel reduction gives conditional means 63/23, 20/23, 45/23, 1, and 43/18 respectively."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-transfer-pair-covariance-formula"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.transfer_pair_covariance_formula"),
                H("Distinct block marks have an explicit covariance in the transfer model"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For n at least two, put u=(23/32)^(n-1). The covariance is u times (1363/1472-(81/256)u). The no-cap sector has one shared fair parity, and the one-cap correction changes a factor only when the cap is at an observed position. Identification with full physical orbits at all n is the written part, not assumed to be kernel-checked."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-transfer-pair-covariance-positive"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondLocalMarkTransfer.transfer_pair_covariance_positive"),
                H("The unconditioned pair covariance is strictly positive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact rational formula has positive prefactor and bracket, in contrast to an independent-block approximation. Exhaustive physical orbit replay at n=1,2,3 compares individual marks, not merely the aggregate count."))), DescribeRole.Theorem))));
}
