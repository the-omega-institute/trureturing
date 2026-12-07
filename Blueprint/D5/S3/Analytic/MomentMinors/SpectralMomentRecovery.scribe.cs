using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class SpectralMomentRecoveryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local power and coalescence curvature identify a moment-determinate law up to reflection.",
        H("Spectral moment recovery from local power and curvature"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hamburger-moment"),
                DeclarationHandle.Create(Prefix + "moment"),
                H("The ordinary Hamburger moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integrate the natural powers of the real spectral variable against the law."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("moment-determinate-law"),
                DeclarationHandle.Create(Prefix + "MomentDeterminate"),
                H("Moment determinacy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A law is moment-determinate if every Borel probability law with all absolute moments and the same ordinary moments equals it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("local-spectral-power"),
                DeclarationHandle.Create(Prefix + "power"),
                H("The spectral power"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the squared modulus of the characteristic function."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("spectral-coalescence-curvature"),
                DeclarationHandle.Create(Prefix + "coalescenceCurvature"),
                H("The centered coalescence curvature"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiply one minus the power by the centered second moment, then subtract the squared modulus of the characteristic-function derivative."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("spectral-moment-recovery"),
                DeclarationHandle.Create(Prefix + "moments_and_law_eq_or_reflected"),
                H("Recovery of the moments and the law up to reflection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let two centered real probability laws have all absolute moments. If their powers and coalescence curvatures agree near zero, either every ordinary moment agrees or every moment agrees after reflecting one of the laws. If one law is moment-determinate, the same alternative gives equality of laws.")),
                    Paragraph(Text("The second derivative of power at zero recovers the variance. The common curvature then yields equality of the powers of the characteristic-function derivatives. The real part of the derivative times the conjugate of the characteristic function is half the derivative of power. Therefore the square of the imaginary part is fixed by the data.")),
                    Paragraph(Text("The product of the difference and sum of the two imaginary parts vanishes near zero. If neither factor has all derivatives zero at zero, choose each factor's least nonzero derivative order. At the sum of these orders, Leibniz's formula has one nonzero term, contradicting local vanishing. Choose the resulting single reflection sign. The characteristic function multiplied by its complex coefficient equals its derivative multiplied by the power. The power takes value one at zero, so differentiation determines the next derivative from derivatives already recovered. Characteristic-function derivatives at zero are powers of the imaginary unit times the moments.")),
                    Paragraph(Text("The result uses exact observations in a neighborhood of zero. In the scalar determinantal occupation model, the two-point determinant gives one minus the power, and the three-point coalescence limit gives the stated curvature. A Fourier parameter with a factor of two pi rescales the lag. Moment determinacy is sufficient for identifying the law, while all moments alone suffice for recovering the moment sequence."))),
                DescribeRole.Theorem))));
}
