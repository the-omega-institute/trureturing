using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ClockOffsetHullDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ClockOffsetHull.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The endpoint triangle characterizes strict separation by one signed weight vector.",
        H("Uniform strict separation across the first-activation window"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("first-activation-endpoint-hull"),
                DeclarationHandle.Create(Prefix + "attainable_hull_and_uniform_separation"),
                H("The endpoint triangle and the common signed separator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For real response scale J and positive command spacing d, the full-mass vector at t has coordinates J sinh(t) and J sinh(t+d). The attainable means are its multiples by a mass p between zero and one, with t between d and 3d. Their convex hull has vertices zero and the full-mass vectors at d and 3d. The triangle reduces to a single point when J is zero.")),
                    Paragraph(Text(
                        "The endpoint coefficients are sinh(3d-t)/sinh(2d) and sinh(t-d)/sinh(2d). The hyperbolic addition formulas give the same interpolation in both coordinates. The coefficients are nonnegative and their sum is at most one. Scaling both by p leaves the remaining convex weight at zero. Each vertex is itself attainable.")),
                    Paragraph(Text(
                        "For any closed coordinate box, one signed weight gives a strictly smaller pairing on every attainable mean than on every point in the box exactly when the box is disjoint from the triangle. The triangle is compact, and strict linear separation applies to it and the closed convex box. In the converse direction, a strict half-space containing the attainable means also contains their convex hull.")),
                    Paragraph(Text(
                        "For the fixed first pair, let s be the positive first rate and b the positive offset radius. Put d=sb and t=s(2b+u) for one shared offset u between minus b and b. The model uses J equal to log(2) over sqrt(2) and a nonnegative unit-mass table with at least two cells. Every other activation occurs at least 4b after the first, so every other cell stays dormant and can hold unused mass.")),
                    Paragraph(Text(
                        "The exact fit test in ClockReadoutBox.first_activation_box_iff checks intersection with the attainable set. The boxes that fail that test and admit no common strict separator are those that miss this set while meeting its triangle. The average of the two full-mass endpoint vectors gives such a point box. It lies on the endpoint edge, and ClockOffsetMidpoint.endpoint_midpoint_pointwise_only proves that each admissible offset fails to fit it. A sampled box requires a verified error bound covering both background-subtracted population means."))),
                DescribeRole.Theorem))));
}
