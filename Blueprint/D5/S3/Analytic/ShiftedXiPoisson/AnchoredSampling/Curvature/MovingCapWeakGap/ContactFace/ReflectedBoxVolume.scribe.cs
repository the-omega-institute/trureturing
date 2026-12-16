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
                          "Fix a radial root and a box with B > 0, |u|, |b| ≤ B and 0 ≤ v ≤ B. For t > 0 and "
                        + "(t,w) sufficiently close to (0,k) with d = w − W(t) > 0, choose any attaining "
                        + "reference for the capped Hessian infimum Q. Let m be its unique interior minimizer "
                        + "of the fixed-reference face energy on the closed face interval and let Eₘ be its "
                        + "normalized excess. The two strict gates accept feasible points whose line Hessian "
                        + "values at arcsin(t²db) and π − arcsin(t²db) are below Q + t²Eₘ + t⁴d²ℓ.")),
                    Paragraph(Text(
                          "Map the box to signed chart coordinates as "
                        + "(m + td u, m + td u + t²d v, td b). The centered reflected energy theorem gives feasible "
                        + "restored depths and |t²db| < 1 throughout that image. The map has absolute volume factor "
                        + "t⁴d³. Measure the symmetric difference of the strict gates inside the image in these "
                        + "signed coordinates. On the rescaled box the model thresholds are "
                        + "c±(u,b) = ((H + D)u² + G₀b² ∓ 4kab − ℓ)/(2a), with a = HD/(H + D) and c₊ "
                        + "for the arcsin branch. The model volume integrates the absolute difference of the "
                        + "two thresholds clipped to [0,B] over the base square.")),
                    Paragraph(Text(
                          "If the two normalized Hessian energies each have uniform model error "
                        + "at most η, the actual volume divided by t⁴d³ differs from that integral "
                        + "by at most 8B²η/a. The two comparisons can change only in strips of "
                        + "length at most η/a in the v direction. The centered reflected energy theorem supplies "
                        + "both uniform energy estimates. As (t,w) tends to (0,k) with t > 0 and d > 0, the "
                        + "normalized volume converges to the clipped integral on each fixed box for every "
                        + "attaining reference. The parameter window for any fixed tolerance works for every real ℓ."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactFace/ReflectedEnergyLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactSignedDensity")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactSublevelVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactBranchDisagreementVolume"))
        ]));
}
