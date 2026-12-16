using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class FixedReferenceDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Response of the whole-chart disagreement volume",
        H("Response of the whole-chart disagreement volume"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-fixed-reference-cutoff-response"),
                DeclarationHandle.Create(Module + ".moving_cap_fixed_reference_cutoff_response"),
                H("Fixed-reference response at two microscopic cutoffs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take the local contact curve W and write d=w−W(t)>0. Fix one attaining reference and its unique interior face minimum m on the designated interval. At each fixed real cutoff parameter ℓ, define V(ℓ) as the signed-chart Lebesgue volume of the symmetric difference at strict cutoff Q+t²E(m)+t⁴d²ℓ.")),
                    Paragraph(Text("For fixed ℓ₁ and ℓ₂, as positive t and d tend to zero with w tending to k, the quotient [V(ℓ₂)−V(ℓ₁)]/(t³d³) tends to 16k√a(ℓ₂−ℓ₁)/(G√H), where a=HD/(H+D). One parameter window works for all attaining references at each chosen pair and error tolerance.")),
                    Paragraph(Text("The exact angular slice comparisons give the increment as a weighted thin shell in the same feasible depth chart. The normalized cap line is tangent to the limiting ellipse. The radial slope and a uniform bound for clipped shells give the coefficient after integration. The comparison error divided by the microscopic separation scale tends to zero with d²."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell"))
        ]));
}
