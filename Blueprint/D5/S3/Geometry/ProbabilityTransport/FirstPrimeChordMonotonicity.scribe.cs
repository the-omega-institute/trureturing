using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class FirstPrimeChordMonotonicityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/FirstPrimeChordMonotonicity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A chord through two active first-prime responses has negative offset derivative at a bracketed abscissa.",
        H("Monotonic chord height in the active first-prime window"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("derivative-neg"),
                DeclarationHandle.Create(Prefix + "derivative_neg"),
                H("The chord descends as the common offset increases"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take rates 0<a<b, command spacing d>0, and clock time t>0. Both paired responses "
                        + "are active and their effective times lie strictly within the first-prime window "
                        + "when log(2)<a*t and b*(t+d)<log(3). For rate s the two response coordinates "
                        + "are sinh(s*t-log(2)) and sinh(s*(t+d)-log(2)). The slope comparison uses one common gain unit. "
                        + "At a fixed abscissa x strictly between the two first-response coordinates, "
                        + "the derivative of the slow-fast chord height with respect to t is negative.")),
                    Paragraph(Text(
                        "Apply Cauchy's mean-value theorem along the rate variable between a and b. "
                        + "At the intermediate rate the first hyperbolic cosine is at most the second, "
                        + "since both arguments are nonnegative and the second is larger. The chord slope "
                        + "is therefore at least (t+d)/t.")),
                    Paragraph(Text(
                        "Along a single rate curve the offset tangent has slope equal to the second "
                        + "hyperbolic cosine divided by the first. The derivative of the hyperbolic cosine "
                        + "is bounded above by sinh(log(3)-log(2))=5/12 on the relevant interval. "
                        + "Since s*t<log(3)<12/5 and the first hyperbolic cosine is at least one, "
                        + "the tangent slope is strictly below (t+d)/t. This holds for both vertices.")),
                    Paragraph(Text(
                        "Differentiation of the interpolation expresses the chord-height derivative "
                        + "as the positive barycentric average of the two vertical velocities after "
                        + "subtracting the chord slope times each horizontal velocity. Both adjusted "
                        + "velocities are negative. Thus the chord has no stationary height while the "
                        + "two effective-time constraints and the abscissa bracket hold. "
                        + "The conclusion concerns the chord joining these two active vertices. "
                        + "Activation crossings, other hull faces and additional prime terms require "
                        + "separate analysis."))),
                DescribeRole.Theorem))));
}
