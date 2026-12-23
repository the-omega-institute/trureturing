using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingRatioThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A radical threshold determines the comparison with the optimal inner ratio.",
        H("Exact threshold for the optimal three-reading ratio"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("original-cost-threshold"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingRatioThreshold.original_cost_threshold"),
                H("Comparison with the minimizing inner ratio"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take three readings at depths 0, tx, and ty with a common absolute error bound, "
                        + "scale 0 < t ≤ 1, and feasible ratios 0 < x < y ≤ 1. "
                        + "The cost is the induced infinity norm of the inverse sampling matrix multiplied by πt³. "
                        + "The three-reading uniqueness theorem gives a unique minimizing pair for this cost. "
                        + "Its outer ratio is y=1 and its inner ratio satisfies 2/3 < x < 5/7.")),
                    Paragraph(Text(
                        "At a test ratio r in [2/3,5/7], put u=1−r, A=u²−10u+4, "
                        + "and S=4u/(A+√(A²−8u³)). The threshold is T=(1−S²)/r. "
                        + "Then r<x exactly when T<t, and r=x exactly when T=t. For test ratios outside the interval, the bracket determines the comparison.")),
                    Paragraph(Text(
                        "On the outer boundary the normalized cost is F(t,r)=(1+√(1−tr))/(r²(1−r))−t/(4r). "
                        + "With s=√(1−tr), the derivative has the sign of As−2u−u²s². "
                        + "The factor remaining after subtraction at the root S is A−u²(s+S), which is positive on the comparison interval. "
                        + "Strict convexity relates this sign and its zero to the interior minimum.")),
                    Paragraph(Text(
                        "The restriction 0<t≤1 belongs to the three-reading model. Positive t keeps the three sample depths distinct. "
                        + "The upper bound keeps every admissible physical depth in [0,1] and guarantees positive radicands at inner ratios. "
                        + "The formula is a comparison rule for the cap-three, equal-tolerance design. It includes the scale t=1."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling"))
        ]));
}
