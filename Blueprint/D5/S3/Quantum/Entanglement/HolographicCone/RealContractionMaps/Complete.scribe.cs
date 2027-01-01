using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps;

internal sealed class CompleteDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/grimaldi2026realcontraction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real completeness and balanced eleven-party Boolean separation.",
        H("Complete"),
        Blocks(
            Paragraph(Text("Under ZeroConsistent, real validity of a rational specification is equivalent to a rational box certificate. The proof transports graph entropy and contraction distances across the rational-to-real embedding. Coarea supplies the common predecessor thresholds and truncation identity for cut potentials and Boolean output distributions. Unit supplies the balanced eleven-party Boolean separation.")),
            Describe.Lean(
                DescribeId.Create("entry0"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Complete.rational_hei_valid_iff_exists_rational_rcm"),
                H("rational_hei_valid_iff_exists_rational_rcm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any rational specification satisfying ZeroConsistent, validity of its real-coefficient graph inequality is equivalent to existence of a rational-valued box real contraction map. Strictly positive right coefficients suffice for ZeroConsistent."))),
                DescribeRole.Theorem))));
}
