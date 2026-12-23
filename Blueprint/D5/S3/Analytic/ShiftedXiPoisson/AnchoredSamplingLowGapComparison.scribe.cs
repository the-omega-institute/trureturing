using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingLowGapComparisonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict decrease of the attained quadratic gap at every positive scale",
        H("Comparison between any two positive scales"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gap-strict-antitone-all-positive"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingLowGapComparison.gap_strictAntiOn_all_positive"),
                H("The attained normalized coefficient strictly decreases throughout the positive scale interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the anchored three-reading design with a common absolute error tolerance and multiplicity cap three, choose an interior minimizer of the normalized cost at each scale in (0,1]. Choose an interior minimizer of the extended quadratic-gap quotient about each of these cost minimizers. The attained quotient value strictly decreases on (0,1].")),
                    Paragraph(Text("On the lower range, 306 adjacent rational cells enclose the cost and quotient minimizers and certify the negative scale derivative at a fixed test ratio. The logarithmic derivative can change sign within a cell, so the rational evaluator bounds its square by multiplying two enclosures of the same derivative.")),
                    Paragraph(Text("Given two positive scales in the cell incident to zero, apply the comparison on the closed interval obtained by cutting the cell at a positive rational lower bound for the smaller scale. Each evaluation still lies in the certified cell. At the larger scale the attained coefficient is bounded above by the quotient evaluated at the smaller scale's minimizing ratio. The cell comparisons join at their shared endpoints, and the upper-range comparison joins at three quarters."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient"))
        ]));
}
