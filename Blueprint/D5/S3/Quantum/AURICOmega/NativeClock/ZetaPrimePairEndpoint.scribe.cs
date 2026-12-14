using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class ZetaPrimePairEndpointSourceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/ZetaPrimePairEndpoint.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026primephasedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bilateral depth readout from actual zeta-zero occurrences", H("Bilateral depth readout from actual zeta-zero occurrences"), Blocks(
            Result("actual-paired-labels", "zeta_sameOrdinate_label_limits", "The label limits for the positive zero sample", "The frozen D5.S3.Zeros.GRH.riemannHypothesis supplies the critical-line reduction. The fixed-base phase and zero-count limits make the normalized nonconstant character integrals tend to zero for the multiplicity-weighted sample."),
            Result("actual-endpoint-optima", "zeta_sameOrdinate_endpoint_limits", "The full and reset observations attain both limits", "The routes have equal prior probabilities and draw independently with replacement between steps. The two reset inputs read the same sampled word. The full operator optimum, two-reset optimum, and fixed reset decision tend to seven eighths for distinct clocks and three quarters for a repeated clock."))));

    private static DocumentBlock Result(string id, string declaration, string title, string explanation) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
