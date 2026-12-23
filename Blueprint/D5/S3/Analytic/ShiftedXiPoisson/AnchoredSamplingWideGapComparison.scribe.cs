using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingWideGapComparisonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict decrease of the sharp gap coefficient near unit scale",
        H("Comparison on the upper scale interval"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gap-strict-antitone-near-one"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWideGapComparison.gap_strictAntiOn_near_one"),
                H("Strict decrease on the closed scale interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the anchored three-reading design with a common absolute error tolerance and multiplicity cap three, choose a cost minimizer a(t) and a minimizer b(t) of its extended quadratic-gap quotient at every admissible scale. The attained quotient value strictly decreases on the closed interval [99/100, 1]. In particular, it exceeds the unit-scale value at every scale in [99/100, 1).")),
                    Paragraph(Text("On each of 128 closed cells of width 1/12800, rational interval arithmetic brackets both actual minimizers by derivative signs. The arithmetic uses positive denominators and checks square-root enclosures by squaring their endpoints. The curvature of the cost in its minimizing bracket is at least 1. The scale derivative of the quotient at a fixed enclosed test ratio is at most −1.")),
                    Paragraph(Text("For two scales in a cell, fix the quotient minimizer at the earlier scale. At the later scale the attained quotient is bounded above by the fixed-ratio value. The signed derivative gives strict decrease on the cell, and adjacent cells combine at their shared endpoint. The earlier scale-dependent lower bound covers a separate small-scale range. The scales between those two ranges still require a comparison."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitCertificate")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitComparison"))
        ]));
}
