using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class TranslatedSamplingCoefficientDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The last coefficient on a translated sampling grid separates singular and regular placements.",
        H("A unique possible singular translate of an odd Nyman sampling grid"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("translated-nyman-sampling-classification"),
                DeclarationHandle.Create(Module + ".translated_sampling_classification"),
                H("Classify fixed-shape translations by the right-endpoint sign"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take an odd support bound M of at least three and an ordered list "
                        + "of offsets whose first entry is zero and whose last entry is "
                        + "less than one. Add a common positive translation t to these "
                        + "offsets. The largest depth is at most one, including equality. "
                        + "Let D(t) be the coefficient of degree M minus one in the interpolant "
                        + "of H(r) = (1 + √(1 − r))²/r² at the translated depths.")),
                    Paragraph(Text(
                        "All barycentric denominators stay fixed under translation. "
                        + "Differentiating the numerator values therefore gives the top "
                        + "interpolation coefficient of H prime. Its interpolation mean "
                        + "value is a derivative of H of order M divided by (M − 1) factorial. "
                        + "The upper bound on that odd derivative gives a slope at most −2M. "
                        + "Endpoint continuity extends the estimate through the last depth one.")),
                    Paragraph(Text(
                        "The first node contributes a positive pole at the left endpoint. "
                        + "There are M minus one negative factors in its denominator, "
                        + "and the other terms stay finite. Thus D tends to positive "
                        + "infinity at the left. A negative right-endpoint value gives "
                        + "a unique interior zero, a zero value gives a unique endpoint "
                        + "zero, and a positive value leaves every translate regular.")),
                    Paragraph(Text(
                        "A zero of D means the exact Nyman coefficient readings are singular "
                        + "for the corresponding positive sampling parameters. The bound "
                        + "on the slope gives |D(t)| at least 2M times the distance "
                        + "from that zero. This bound concerns the interpolation coefficient. "
                        + "A bound for the inverse map under noisy observations also "
                        + "requires its remaining singular values."))),
                DescribeRole.Theorem)),
        []));
}
