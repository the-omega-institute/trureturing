using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyWindowHingeEntropyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyWindowHingeEntropy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The scalar trace coefficient of a positive-part threshold in the Cauchy window.",
        H("The hinge chord integral"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hinge-chord-integral"),
                DeclarationHandle.Create(Prefix + "hinge_chord_integral"),
                H("The weighted chord defect is negative binary entropy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every real threshold t with 0 <= t <= 1, the quotient (max(s - t, 0) - s*(1 - t))/(s*(1 - s)) is Lebesgue integrable on (0, 1). Its integral is -Real.binEntropy(t), the negative binary entropy with natural logarithms.")),
                    Paragraph(Text(
                        "For 0 < t < 1, the quotient equals -(1 - t)/(1 - s) below t and -t/s above t. Each branch stays away from its pole on the interval where it is used. The two logarithmic integrals sum to (1 - t)*log(1 - t) + t*log(t). At either endpoint threshold the quotient vanishes throughout (0, 1)."))),
                DescribeRole.Theorem))));
}
