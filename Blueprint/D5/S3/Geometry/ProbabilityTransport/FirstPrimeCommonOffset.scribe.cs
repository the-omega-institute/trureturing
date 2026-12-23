using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class FirstPrimeCommonOffsetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A starting triangle and the fastest response segments give common-offset feasibility.",
        H("The exact common-offset region in the first-prime window"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-offset-region"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/ProbabilityTransport/FirstPrimeCommonOffset.common_offset_eq"),
                H("The initial triangle and fast segments give the feasible region"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take the closed time interval from t₀ to t₁ with 0<t₀≤t₁ and command "
                        + "spacing d>0. The rates lie in the closed interval from a to b and "
                        + "include both a and b. Require log(2) < a·t₀ and b·(t₁+d) < log(3). "
                        + "At each time take the convex hull of the active response vectors and "
                        + "the dormant zero. The union of those hulls equals the initial triangle "
                        + "together with every segment from zero to a fastest-rate response.")),
                    Paragraph(Text(
                        "At a first coordinate within the initial fastest response, the initial "
                        + "triangle covers the ordinates above the initial fast ray. The upper "
                        + "bounds come from the initial slow ray and the existing upper support. "
                        + "To the right, choose the earliest time whose fast response has the "
                        + "given first coordinate. Any feasible time lies in the suffix starting "
                        + "there. The upper support for that suffix bounds the ordinate by the "
                        + "matched fast response.")),
                    Paragraph(Text(
                        "The final fast ray gives the lower ordinate. The intermediate value "
                        + "theorem applied to the continuous fast response ratio gives one time "
                        + "attaining each ordinate between the applicable fast ray and the final "
                        + "one. The first coordinate divided by the fast first response gives a "
                        + "weight in the unit interval. Zero receives the remaining weight.")),
                    Paragraph(Text(
                        "The initial triangle and each fast segment are available at a single "
                        + "permitted time, which gives the reverse inclusion. Coincident rate "
                        + "bounds reduce each fixed-time hull to a segment. A singleton time "
                        + "interval is also included. Convexifying the union gives the separate "
                        + "four-vertex swept hull."))),
                DescribeRole.Theorem))));
}
