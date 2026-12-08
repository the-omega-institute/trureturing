using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.GoldenCriticalSpectrum;

internal sealed class ScalarMirrorDescentDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Weil/GoldenCriticalSpectrum/ScalarMirrorDescent.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Entire matrix actions on the conjugate evaluations of one scalar entire function have an exact constant-defect classification.",
        H("Scalar Mirror Descent"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("scalar-mirror-descent-classification"),
                DeclarationHandle.Create(Prefix + "scalar_mirror_descent_classification"),
                H("One scalar probe determines the entire matrix defect"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The matrix entries and the scalar input and output are entire, and the input is nonconstant. The ordered pair consists of the input evaluated at a complex argument and at its conjugate; its second value is not conjugated. Polarization extends each coordinate identity to two independent arguments. The upper off-diagonal entry vanishes, the lower diagonal entry is constant, and the remaining defect multiplied by the input is constant.")),
                    Paragraph(Text(
                    "No exponential growth bound, spectral sampling condition or sign condition is required. This statement concerns pointwise matrix actions on scalar evaluation pairs; it does not classify integral operators on the source tests."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scalar-mirror-descent-with-zero"),
                DeclarationHandle.Create(Prefix + "scalar_mirror_descent_with_zero"),
                H("One zero forces a constant scalar filter"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If the nonconstant input has a zero, the constant defect vanishes there. The identity theorem then makes both off-diagonal entries zero and both diagonal entries equal to the same constant. The output is that constant times the input.")),
                    Paragraph(Text(
                    "An even smooth compactly supported source formed by summing opposite translates of a nonnegative even bump has Fourier-Laplace transform twice the product of a cosine and the bump transform. It is nonzero at zero and vanishes at the first cosine zero, so it supplies a scalar probe satisfying the analytic hypotheses. This application supplies a descent obstruction, not positivity of the complete Weil form."))),
                DescribeRole.Theorem)), []));
}
