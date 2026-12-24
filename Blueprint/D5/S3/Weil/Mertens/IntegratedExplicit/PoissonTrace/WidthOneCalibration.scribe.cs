using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace;

internal sealed class WidthOneAngularClockCalibrationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/WidthOneCalibration.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026angularclockmixture");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Width-one Poisson calibration at three delays",
        H("Width-one Poisson calibration at three delays"),
        Blocks(
            Result("normalizer-at-three-halves", "actual_trace_mass_logDeriv", "The logarithmic derivative normalizes the law",
                "At width one the total mass of the occurrence weights equals the real logarithmic derivative of xi at three halves."),
            Result("signed-clock-trace", "actual_signed_char", "Characteristic function of the signed law",
                "The actual signed law retains every zero occurrence with its analytic multiplicity. Its characteristic function equals the normalized cosine trace."),
            Result("three-delay-calibration", "actual_calibration_intervals", "Calibrated values and denominator bounds",
                "At the three selected delays, both inversion denominators satisfy the strict bounds in the manuscript. The proof transports the explicit formula at width one half using the lower bound on the actual ordinates and bounds the trivial-zero tail by a geometric series."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
