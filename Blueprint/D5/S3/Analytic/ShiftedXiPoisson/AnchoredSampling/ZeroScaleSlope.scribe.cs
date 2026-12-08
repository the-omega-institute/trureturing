using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class ZeroScaleSlopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First-order approach to the zero-scale quadratic gap",
        H("The right-hand slope of the sharp normalized coefficient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-gap-coefficient-right-slope"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope.gap_coefficient_right_slope"),
                H("The sharp normalized gap coefficient has right-hand slope −39/8 − (17/4)√3"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix three anchored readings with a shared absolute tolerance and multiplicity cap three. At each scale 0 < t ≤ 1, take any minimizing ratio a(t) of the normalized cost and any minimizing ratio b(t) of the extended quadratic quotient Q(t,r) about a(t). Both minimizations are over (0,1). Let k(t) = Q(t,b(t)) and k₀ = 81/2 + 27√3. Then (k(t) − k₀)/t tends to −39/8 − (17/4)√3 as t tends to zero through those positive scales.")),
                    Paragraph(Text("Write K(r) = 9(3r+1)/(2r²(1−r)). Rationalization of the cost difference and the known limit (a(t)−2/3)/t → 5/324 give a common limit of (Q(t,r)−K(r))/t whenever r tends to b₀ = 1/√3. The optimizing ratios separate in this limit. The inequality K(r) ≥ K(b₀) = k₀ bounds the attained rate below using r = b(t). Optimality at positive scales bounds it above by the same perturbation evaluated at r = b₀.")),
                    Paragraph(Text("Zero is an analytic endpoint of the normalized profile. Inverse sampling uses positive scales."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingSlope"))
        ]));
}
