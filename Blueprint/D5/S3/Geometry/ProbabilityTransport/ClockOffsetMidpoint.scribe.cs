using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ClockOffsetMidpointDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ClockOffsetMidpoint.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first paired commands give an example with a separate certificate for every offset.",
        H("Offset-specific certificates at the first activation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("endpoint-midpoint-pointwise-only"),
                DeclarationHandle.Create(Prefix + "endpoint_midpoint_pointwise_only"),
                H("Endpoint means defeat a common certificate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Assume the first cell has positive rate, the offset radius b is positive, "
                            + "and the activation gap from the first cell to every other cell is at "
                            + "least four b. Use the two fixed commands for the first cell. At each "
                            + "endpoint of the offset interval from minus b to b, place unit mass "
                            + "on that cell to obtain a two-coordinate reading. Average these two "
                            + "vectors to form the observation. "
                            + "At zero tolerance, no nonnegative normalized table with a single "
                            + "shared offset fits this mean. Each offset admits strict signed "
                            + "separation. Every fixed vector of weights fails at one endpoint.")),
                    Paragraph(Text(
                        "The gap forces the other rates to be positive and keeps their responses "
                            + "clipped to zero, including at the last command and the upper offset "
                            + "endpoint. Only the first cell contributes. Write d for its rate times b, t for "
                            + "its first command's shifted argument, and g for the positive gain. "
                            + "The readout has coordinates p times g times sinh(t) and "
                            + "p times g times sinh(t plus d), where p is the first cell's mass. "
                            + "The square of y minus cosh(d) times x, less sinh(d) squared times "
                            + "x squared, is then p squared times g squared times sinh(d) squared. "
                            + "Averaging the endpoint readings rescales the center by cosh(d), "
                            + "which is strictly greater than one. The resulting quadratic value "
                            + "exceeds the maximum for any allowed p. The one-offset separation "
                            + "theorem supplies signed weights at each offset. A fixed linear "
                            + "score averages its endpoint values and cannot strictly exceed both.")),
                    Paragraph(Text(
                        "The 64 original first-prime rates meet the activation-gap assumption at "
                            + "b equal to ten to the power minus ten. For their first command pair, both "
                            + "effective times lie strictly between log two and log three throughout "
                            + "the allowed offset interval. The readings are exact background-subtracted "
                            + "population means. Their spectral reduction uses the critical-line "
                            + "conclusion supplied by D5.S3.Zeros.GRH.riemannHypothesis and one common "
                            + "zero ordinate independent of the prepared rate triple."))),
                DescribeRole.Theorem))));
}
