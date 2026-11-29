using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class AnchoredClockCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An anchored exterior-clock calibration can hide a split pole at fixed positive residue mass.",
        H("A calibration obstruction at fixed residue mass"),
        Blocks(Describe.Lean(
            DescribeId.Create("anchored-clock-calibration-obstruction"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/AnchoredClockCalibration."
                + "anchored_clock_calibration_obstruction"),
            H("One exact anchor does not fix the calibrated response"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Choose a small positive pole parameter. Place the two poles at opposite points "
                + "with equal residues, and put the single pole at the square of that parameter. "
                + "The increasing calibration fixes one and makes the responses agree at every "
                + "nominal exterior label. At true frequency two they differ."))),
            DescribeRole.Theorem))));
}
