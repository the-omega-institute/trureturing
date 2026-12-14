using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class ZetaPrimePairEndpointSourceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/ZetaPrimePairEndpoint.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026primephasedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bilateral depth readout from actual zeta-zero occurrences", H("Bilateral depth readout from actual zeta-zero occurrences"), Blocks(
            Result("actual-paired-labels", "zeta_sameOrdinate_label_limits", "The label limits for the positive zero sample", "The frozen cutoff phase limit and positive zero-count asymptotic apply to the multiplicity-weighted sample."),
            Result("actual-endpoint-optima", "zeta_sameOrdinate_endpoint_limits", "The full and reset observations attain both limits", "At equal depth priors the full projective operator and the two reset readings share the limits seven eighths and three quarters for the two protocols."))));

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
