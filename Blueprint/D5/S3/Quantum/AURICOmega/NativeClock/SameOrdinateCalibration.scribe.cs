using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class SameOrdinateCalibrationSourceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/SameOrdinateCalibration.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026primephasedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Calibration from one sampled ordinate", H("Calibration from one sampled ordinate"), Blocks(
            Result("paired-circle-labels", "sameOccurrence_label_limits", AssessedProvenance.FromLiterature(Source), "Joint and diagonal label limits", "At each nonzero mixed mode, the cutoff sum divided by height is eventually bounded. The multiplicity count is eventually positive, and the ratio of height to count tends to zero. This gives vanishing nonconstant character integrals for the frozen joint and repeated-first floor-label law."),
            Result("paired-endpoint-limits", "sameOrdinate_endpoint_limits", AssessedProvenance.FromRepo(Source), "Full projective and reset endpoint limits", "Convergence of the finite pair weights gives the endpoint optima and the success of the fixed reset rule in the limit. The strict gaps at the limiting laws give the same optimal decision for the two observers at all sufficiently large heights."))));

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
