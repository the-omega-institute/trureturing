using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class NegativeGapDerivativeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Negative derivative of the attained gap",
        H("The optimal coefficient has strictly negative derivative at each interior scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-attained-gap-derivative-negative"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapDerivative.attained_gap_deriv_neg"),
                H("The sharp normalized quadratic gap has negative scale derivative"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the three-reading model with a common absolute error bound and multiplicity cap three, fix a scale strictly between zero and one. Suppose the cost anchor and quotient ratio select their respective interior minima throughout a neighborhood of that scale. The resulting attained coefficient has strictly negative derivative there.")),
                    Paragraph(Text("At any interior base scale, hold the quotient ratio at its minimizing value there and let the cost anchor continue to vary. The resulting quotient agrees with the attained coefficient at the base scale and bounds it from above nearby. Both functions are differentiable by the analytic optimizer paths and separation of the ratios. Their difference has a local minimum at the contact point, so their derivatives agree.")),
                    Paragraph(Text("The minimizing ratios lie in the brackets of a certified rational scale interval. The derivative with the quotient ratio held fixed is strictly negative within that interval. Every interval used has distinct endpoints, which identify its within-interval derivative with the ordinary derivative even at a junction. For the interval adjoining zero, a positive rational lower bound below the base scale keeps the certificate in the admissible range."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleAnalytic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingLowGapComparison")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWideGapComparison"))
        ]));
}
