using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class ReflectedBoxVolumeDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflected disagreement volume in a rescaled box",
        H("A clipped integral for local reflected disagreement"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-reflected-box-volume"),
                DeclarationHandle.Create(Contact + "ContactFace/ReflectedBoxVolume.actual_reflected_box_volume"),
                H("The normalized volume and its finite-parameter error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a radial root and a box with |u|, |b| ≤ B and 0 ≤ v ≤ B. "
                        + "Above contact write d = w − W(t), let m minimize the fixed-reference face "
                        + "energy, and let Eₘ be its normalized excess. Use the actual reflected "
                        + "gates at raw Hessian cutoff Q + t²Eₘ + t⁴d²ℓ.")),
                    Paragraph(Text(
                          "Map the box to signed chart coordinates as "
                        + "(m + td u, m + td u + t²d v, td b). The absolute volume factor is t⁴d³. "
                        + "On the box, each model gate accepts v greater than its threshold c₊ or c₋. "
                        + "Clip each threshold to [0,B]. The model volume is the integral over "
                        + "the base square of the absolute difference of these two clipped values.")),
                    Paragraph(Text(
                          "If the two normalized Hessian energies each have uniform model error "
                        + "at most η, the actual volume divided by t⁴d³ differs from that integral "
                        + "by at most 8B²η/a. The two comparisons can change only in strips of "
                        + "length at most η/a in the v direction. The centered energy limit makes "
                        + "the normalized volumes converge on each fixed box for all attaining "
                        + "reference directions and uniformly in the normalized cutoff."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactFace/ReflectedEnergyLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactSignedDensity")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactSublevelVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactBranchDisagreementVolume"))
        ]));
}
