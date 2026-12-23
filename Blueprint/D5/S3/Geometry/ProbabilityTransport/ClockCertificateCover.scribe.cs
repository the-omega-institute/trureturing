using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ClockCertificateCoverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ClockCertificateCover.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At most two strict signed certificates exclude every infeasible rectangle.",
        H("Two interval certificates for the first paired clock commands"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("first-activation-certificate-split"),
                DeclarationHandle.Create(Prefix + "splitAt"),
                H("The split from the first observed upper bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For scale J, spacing d and first-coordinate upper bound x, take the inverse hyperbolic sine of x divided by J, clipped below at d and above at 3d. With J and d positive and x between the full-mass endpoint readings, this is the offset whose full-mass first coordinate equals x."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("first-activation-two-intervals"),
                DeclarationHandle.Create(Prefix + "disjoint_box_has_two_interval_certificates"),
                H("Two closed intervals suffice whenever the rectangle is infeasible"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Assume positive J and d. Fix a nonempty closed coordinate rectangle that misses the attainable means. Split the scaled offset window from d to 3d at the clipped inverse hyperbolic sine of the first upper bound divided by J. There is one signed weight vector for each of the two closed subintervals. Its weighted sum on the two means is strictly below its value at every point of the rectangle, uniformly over the subinterval and over all first-cell masses between zero and one.")),
                    Paragraph(Text(
                        "Use the endpoint inequalities of the exact fit test. If the first-coordinate ranges miss, a signed first coordinate separates. If the rectangle lies below the lower endpoint ray on the horizontal overlap, a signed second coordinate or the lower ray slope separates. In the remaining case the rectangle lies above the maximum second mean at the clipped first upper bound.")),
                    Paragraph(Text(
                        "In that last case the endpoint regimes use a single vertical or slope bound. At an interior split, the full-mass first mean reaches the observed first upper bound and the full-mass second mean is strictly below the observed second lower bound. Use the second coordinate on the earlier interval, where the full-mass second mean is increasing. On the later interval, subtract the response ratio at the split times the first coordinate from the second. The ratio decreases, so every attainable score is nonpositive and every point of the rectangle has strictly positive score. Both inequalities hold at the split.")),
                    Paragraph(Text(
                        "The endpoint hull criterion decides whether one vector suffices. A rectangle that misses the attainable set but meets the triangle requires two. For the fixed first paired commands, let the positive first rate be s and the positive offset radius be b, with d=sb and J equal to log(2) over sqrt(2). Take one common offset and one nonnegative unit-mass table. Activations in every other cell follow the first by at least 4b, and at least one dormant cell is available for the residual mass. Sampled rectangles require a verified bound covering both exact background-subtracted population means."))),
                DescribeRole.Theorem))));
}
