using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactBranchInactiveLimitDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed angular disagreement far above the contact threshold",
        H("The inactive contact regime"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unbounded-inactive-branch-limit"),
                DeclarationHandle.Create(Moving + "ContactBranchInactiveLimit.unbounded_inactive_branch_limit"),
                H("Disagreement volume far above the contact threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                           "Use the radial root, contact threshold W*, and signed disagreement event "
                        + "at the attained Hessian infimum plus s²t². As t tends to zero from above, suppose w→k, s→0 "
                        + "with s eventually positive, and (w−W*(t))/s→+∞. For every eventually "
                        + "attaining reference, vol(E)/(ts³) tends to 32k/(3G₀√H).")),
                    Paragraph(Text(
                          "The depth gap in units of s tends to positive infinity and the contact "
                        + "multiplier is eventually zero. Each fixed centered depth pair becomes "
                        + "feasible, so the reflected slice has the full elliptical limit with density "
                        + "8Dk|v|/G₀ away from the unit energy level. Integrating |v| over "
                        + "Hu²+Dv²<1 gives 4/(3D√H)."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactMultiplier")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchFiniteLimit"))]));
}
