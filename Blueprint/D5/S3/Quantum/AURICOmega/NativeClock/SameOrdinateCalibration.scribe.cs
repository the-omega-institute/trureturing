using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class SameOrdinateCalibrationSourceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/SameOrdinateCalibration.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026primephasedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Calibration from one sampled ordinate", H("Calibration from one sampled ordinate"), Blocks(
            Result("paired-circle-labels", "sameOccurrence_label_limits", "Joint and diagonal label limits", "The normalized nonconstant character integrals tend to zero by the fixed-frequency estimate for the base 2^m 3^n or its reciprocal, whichever exceeds one. Apply the frozen joint and repeated-first floor-label law to the multiplicity-weighted real phases."),
            Result("paired-endpoint-limits", "sameOrdinate_endpoint_limits", "Full projective and reset endpoint limits", "The endpoint optima vary continuously with the finite pair weights, so the two limiting label laws give the stated success probabilities."))));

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
