using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class ActualGrowingBoxVolumeDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflected disagreement on growing actual boxes",
        H("A common divergent width for the reflected Hessian gates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-growing-box-volume"),
                DeclarationHandle.Create(Contact + "ActualGrowingBoxVolume.actual_growing_box_volume"),
                H("Transfer of the three-halves volume law to feasible boxes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a radial root and use the local contact curve W, the attaining "
                        + "capped Hessian references and the common face interval. There is a positive "
                        + "integer width B(t,w) that tends to infinity as (t,w) tends to (0,k) "
                        + "with t > 0 and d = w−W(t) > 0. It is independent of the attaining "
                        + "reference and the real normalized cutoff ℓ.")),
                    Paragraph(Text(
                          "Center the box at the unique fixed-reference face minimizer m. "
                        + "The sample image of the box lies in the depth triangle and in the "
                        + "range of the two reflected angle branches. For each fixed ℓ, uniformly "
                        + "over attaining references, the volume at the strict cutoff "
                        + "Q+t²E(m)+t⁴d²ℓ divided by t⁴d³B(t,w)^(3/2) tends to "
                        + "16k(2a)^(3/2)/(3G√(H+D)).")),
                    Paragraph(Text(
                          "Choose the greatest qualifying positive width n up to the ceiling "
                        + "of 1/t. The qualification is a local window ensuring feasibility and "
                        + "both energy errors at most a/(8n²+1). Every fixed positive width "
                        + "qualifies eventually. The error in the volume after division by t⁴d³ "
                        + "is then less than one, and the quadratic model supplies its "
                        + "square-root remainder. A prescribed growth rate or the full chart "
                        + "requires additional estimates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedEnergyLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedBoxVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedGrowingBoxVolume"))
        ]));
}
