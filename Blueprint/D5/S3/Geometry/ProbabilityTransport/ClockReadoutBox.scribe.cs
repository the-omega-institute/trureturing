using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ClockReadoutBoxDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ClockReadoutBox.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two endpoint tests and a horizontal overlap decide the first-activation fit.",
        H("Fitting a closed box to the first paired clock commands"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("first-activation-upper-readout"),
                DeclarationHandle.Create(Prefix + "upperReadout"),
                H("The upper second mean at a fixed first mean"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write J for log(2) over sqrt(2), d for the product of the first rate and the offset radius, and x for the first mean. The upper bound is the lesser of the ray of slope sinh(2d)/sinh(d) and the hyperbolic bound cosh(d) x + sinh(d) sqrt(J squared + x squared). "
                        + "The earliest offset with enough first-cell response realizes it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("first-activation-box-fit"),
                DeclarationHandle.Create(Prefix + "first_activation_box_iff"),
                H("An exact test for arbitrary closed readout rectangles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Only the first cell responds under the fixed pair, since every other activation is at least four offset radii later. At least one other cell must be available to hold the unused mass. The possible first means extend from zero to J sinh(3d). For first mean x, the second mean ranges from sinh(4d) x / sinh(3d) to the upper readout. "
                            + "The ratio of the two responses decreases with the offset, and continuity fills the interval after the first-cell mass is chosen to keep the first mean fixed.")),
                    Paragraph(Text(
                        "Intersect the observed first-coordinate interval with the possible first means. A fit requires this intersection to be nonempty, the lower second mean at its left endpoint to be at most the observed upper second limit, and the upper second mean at its right endpoint to be at least the observed lower second limit. "
                            + "For the converse, take the largest first mean in the intersection whose lower second mean stays within the observed upper limit. Its second-mean interval meets the observed interval, and an admissible offset and common table realize a point of intersection. The origin and point rectangles are included.")),
                    Paragraph(Text(
                        "The criterion applies to exact background-subtracted population means for a common offset and nonnegative unit-mass table. A measured rectangle needs a verified mean-error bound. For the original 64-cell spectral calibration, the critical-line locations follow from D5.S3.Zeros.GRH.riemannHypothesis and the zero ordinate is shared independently of the prepared rates."))),
                DescribeRole.Theorem))));
}
