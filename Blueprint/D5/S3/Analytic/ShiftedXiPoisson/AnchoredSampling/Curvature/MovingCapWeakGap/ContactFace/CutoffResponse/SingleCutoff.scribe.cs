using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class SingleCutoffDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoff";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Feasibility loss for one actual signed cutoff",
        H("Feasibility loss for one actual signed cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-fixed-reference-single-cutoff-clipping"),
                DeclarationHandle.Create(Module + ".moving_cap_fixed_reference_single_cutoff_clipping"),
                H("Cubic feasibility loss at one cutoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a radial root and L>0. For t>0 and w above the contact curve, set d=w−W(t) and use one attaining reference with its closed-face minimum m. The two strict signed gates have the common threshold Q+t²E(m)+t⁴d²ℓ. The result is uniform for ℓ in [−L,L] and for all attaining references in one parameter window.")),
                    Paragraph(Text("In the chart scaled by d, the weighted integral over the excluded half-plane is at most Ct³. On the same elliptic disk, the absolute difference between V(ℓ)/(td³) and the weighted sublevel integral over both half-planes is at most Ct³+Jd²t².")),
                    Paragraph(Text("The estimate isolates the clipping term. The first correction to an individual cutoff volume along a general contact path still requires the variation of the uncut integral."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ReferenceChart")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference"))
        ]));
}
