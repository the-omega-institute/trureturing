using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class TwoActiveClockCertificateRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/TwoActiveClockCertificateRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two active clock cells can preclude a cover by two strict interval certificates.",
        H("A two-active-cell obstruction to two interval certificates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("A two-interval certificate bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let the gain J, offset radius b and command spacing h be positive, and "
                        + "let the two rates satisfy s1 > s2 > 0. The first command T satisfies "
                        + "s2(T - b) > log 2. At either command T + i h, for i equal to 0 or 1, "
                        + "the response of rate s at offset u is J sinh(s(T + i h + u) - log 2). "
                        + "At a fixed offset the attainable means form the convex hull of the two "
                        + "response vectors and zero. The zero vertex permits unused mass on a "
                        + "dormant cell. For every closed coordinate rectangle disjoint from "
                        + "this hull at each u in [-b,b], the claim asks for a split u0 in the "
                        + "window and one signed linear functional for each closed subinterval "
                        + "[-b,u0] and [u0,b]. On its entire subinterval each functional must be "
                        + "strictly smaller on every attainable mean than at every rectangle point."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A point box defeating every two-interval split"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take J = 1, rates 6 and 1, and h = log(5/4). In the variable "
                            + "z = exp(T + u), let L = 201/100 and R = 47/20 be the two "
                            + "window endpoints. Set T = (log R + log L)/2 and "
                            + "b = (log R - log L)/2. Since L > 2, both cells are active "
                            + "throughout the window. Set M = (5/4)^6 and use the point "
                            + "rectangle at (16, 16M + 3/40).")),
                    Paragraph(Text(
                        "Write each coordinate as z^n/4 - 1/z^n at the first command "
                            + "and use 5z/4 in place of z at the second command. At "
                            + "horizontal coordinate 16, the ray through the fast response "
                            + "and the chord between the two responses both lie strictly "
                            + "below the point. For the chord, clear positive denominators "
                            + "and expand the height gap in t = z - 2. Its constant, "
                            + "linear and quadratic terms are bounded below by "
                            + "160 - 1800t + 19000t^2, which is positive, and all remaining "
                            + "coefficients are nonnegative. This excludes the point from "
                            + "the fixed-offset triangle throughout the closed window.")),
                    Paragraph(Text(
                        "Let U = 83/40 be the witness in the z-coordinate and "
                            + "uStar = log U - T its offset in [-b,b]. The point is in "
                            + "both mixed-offset triangles. "
                            + "The earlier triangle uses zero, the slow response at L, "
                            + "and the fast response at U. The later triangle uses zero, "
                            + "the slow response at U, and the fast response at R. At the "
                            + "same horizontal coordinate the point lies between the fast "
                            + "ray and the corresponding chord in each triangle. A split at "
                            + "or after uStar leaves the earlier triangle's vertices together. "
                            + "A split before uStar leaves the later triangle's vertices together. "
                            + "Linearity then rules out strict separation on the affected side.")),
                    Paragraph(Text(
                        "The counterexample uses independently prescribed active rates and "
                            + "commands. Applying it to a specified cell system requires that "
                            + "the rates, activation window and dormant mass reservoir be "
                            + "available in that system."))),
                DescribeRole.Theorem))));
}
