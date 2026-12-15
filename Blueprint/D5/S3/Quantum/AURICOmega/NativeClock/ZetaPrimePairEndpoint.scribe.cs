using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class ZetaPrimePairEndpointSourceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/ZetaPrimePairEndpoint.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026primephasedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bilateral depth readout from actual zeta-zero occurrences", H("Bilateral depth readout from actual zeta-zero occurrences"), Blocks(
            Result("actual-paired-labels", "zeta_sameOrdinate_label_limits", AssessedProvenance.FromLiterature(Source), "The label limits for the positive zero sample", "The frozen D5.S3.Zeros.GRH.riemannHypothesis supplies the critical-line reduction. The fixed-base phase estimate at each nonzero mixed mode gives bounded height-normalized sums. Conjugation covers bases below one. The zero-count limit supplies eventual positivity and the vanishing ratio of height to count."),
            Result("actual-endpoint-optima", "zeta_sameOrdinate_endpoint_limits", AssessedProvenance.FromRepo(Source), "The full and reset observations attain both limits", "The routes have equal prior probabilities and draw independently with replacement between steps. The two reset inputs read the same sampled word. The full operator optimum, two-reset optimum, and fixed reset decision tend to seven eighths for distinct clocks and three quarters for a repeated clock. At all sufficiently large heights the fixed reset rule achieves the exact optimum for each observer in both cases."))));

    private static DocumentBlock Result(string id, string declaration, AssessedProvenance provenance, string title, string explanation) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            provenance,
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
