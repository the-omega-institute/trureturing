using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedEndpointSlopeDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedEndpointSlope";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cap mass on strict tails detects the feasible moment defects and the endpoint slope constraints.",
        H("Endpoint criteria for compact capped affine slopes"),
        Blocks(Describe.Lean(
            DescribeId.Create("classify-compact-slope-attainment"),
            DeclarationHandle.Create(Gid + ".classify_compact_slope_attainment"),
            H("Moment signs and optimal endpoint slopes"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let a compact real carrier have least time a and greatest time z. "
                    + "The finite cap is carried by this set. For positive budget, a positive "
                    + "moment defect is feasible exactly when the cap has positive mass below z. "
                    + "A negative defect is feasible exactly when it has positive mass above a.")),
                Paragraph(Text(
                    "Absence of the corresponding strict tail concentrates the cap at z or a. "
                    + "For a readout continuous on the carrier, positive cap mass and positive budget, "
                    + "the equal-moment maximum is zero "
                    + "in either endpoint case. The affine slope attains that value precisely "
                    + "when the corrected readout is maximized at the endpoint.")),
                Paragraph(Text(
                    "At a lower endpoint the slope is at least every secant from that point. "
                    + "At an upper endpoint it is at most every secant from that point. "
                    + "With zero cap, zero budget or a singleton carrier, every feasible pair "
                    + "has zero moment and readout differences."))),
            DescribeRole.Theorem))));
}
