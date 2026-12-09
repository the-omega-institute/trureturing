using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class MeasurementShellScreensDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/MeasurementShellScreens";
    private const string Digest = "Two symmetric optical kicks certify the sharp three-screen calibration.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Sharp optical calibration with three area screens"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-three-screen-calibration"),
                DeclarationHandle.Create(Gid + ".sharp_three_screen_calibration"),
                H("The midpoint screen minimizes the worst possible error in the area derivative"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Free propagation after a thin kick makes the signed area a quadratic "
                        + "in affine distance. Quadratic interpolation recovers its initial "
                        + "derivative. The trace of the optical matrix gives this derivative "
                        + "after multiplication by the true crossing area.")),
                    Paragraph(Text(
                        "For screens at zero, x and H with zero < x < H, each area reading "
                        + "may have absolute error at most ε. The worst possible slope error "
                        + "is 2Hε divided by x(H−x). For ε > 0 the unique best placement "
                        + "is x=H/2, with error 8ε/H.")),
                    Paragraph(Text(
                        "Two symmetric kicks with positive area throughout the interval can "
                        + "produce the same three reported values. Their derivatives differ "
                        + "by twice the error bound, which gives a lower bound for every estimator. "
                        + "The crossing area can differ between the two scenarios."))),
                DescribeRole.Theorem))));
}
