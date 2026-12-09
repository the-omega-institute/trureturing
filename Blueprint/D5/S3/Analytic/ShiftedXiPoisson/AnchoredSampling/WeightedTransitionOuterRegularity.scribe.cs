using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedTransitionOuterRegularityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp regularity of the weighted outer depth",
        H("The outer depth is continuously differentiable with unequal one-sided second derivatives"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-outer-depth-sharp-regularity"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity"
                    + ".weighted_outer_depth_sharp_regularity"),
                H("The actual outer-depth derivative has one-sided slopes zero and −2C²"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive anchor and inner tolerances α and β at scale one. "
                        + "For each δ ≤ α, take the outer depth vδ of a minimum of the original "
                        + "weighted cost over 0 < x < v ≤ 1 with outer tolerance γ = α − δ. "
                        + "The function vδ is continuously differentiable near δ = 0 and has "
                        + "first derivative zero at the threshold. Its first derivative has "
                        + "one-sided derivatives 0 on the left and −2C² on the right. "
                        + "Here C > 0 is the quadratic transition's signed-root slope. "
                        + "Thus the second derivative at zero does not exist.")),
                    Paragraph(Text(
                        "The endpoint criterion gives the constant depth one on the left. "
                        + "The analytic root branch Q gives actual right-hand depth 1 − Q², "
                        + "with Q(0) = 0. The frozen limit of Q(δ)/δ identifies Q′(0) as C. "
                        + "The square gives a vanishing first derivative and second derivative "
                        + "−2C² for the right branch. Equality of the first derivatives gives "
                        + "continuous differentiability across the join."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic"))
        ]));
}
