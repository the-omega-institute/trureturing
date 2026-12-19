using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class TailSubcriticalJointSitesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/TailSubcriticalJointSites";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Below the critical cutoff, the same finite assignment meets both errors exactly under the diverging normalized budget.",
        H("The joint site budget below the critical ordinate cutoff"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-tail-subcritical-sites-joint-iff"),
                DeclarationHandle.Create(Gid + ".referenceLaw_tail_subcritical_sites_joint_iff"),
                H("The necessary and sufficient budget for the two distortions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix 1/4 < κ < 1/3 and a, B > 0. Let H = exp(κL), "
                        + "F(u) = u/(log u)^3, and w(u) = a sqrt(1+B²/u²). "
                        + "The natural site budget n(L) divided by exp((1−3κ)L)L² tends "
                        + "to infinity exactly when, for each δ > 0 and all sufficiently "
                        + "large L, a single measurable assignment to at most n(L) "
                        + "allowed sites strictly above H achieves absolute readout "
                        + "distortion at most δ/L² and integrated relative sector-time "
                        + "error at most δ exp(−L)/L. Both integrals use the restriction "
                        + "of the reference measure to (H, ∞), retaining its mass. "
                        + "The relative error divides the absolute time difference by "
                        + "max(w(u), w(Q(u))). The allowed set has full reference measure. It can be the "
                        + "set of original ordinates.")),
                    Paragraph(Text(
                        "The sector-time floor yields necessity on every bounded "
                        + "normalized-budget slice. For sufficiency put R = exp(L/3), "
                        + "d = L^(−2) and m = floor(n(L)/3). On (H,R], refine the "
                        + "logarithmic cells of width d with m cells of equal width in "
                        + "H²/u². The two labels are ordered by height, so the occupied "
                        + "intersections cost at most the sum of their label counts up "
                        + "to a fixed additive constant. Choose one allowed point per "
                        + "occupied intersection. An arbitrary full-measure allowed set "
                        + "contains a measurable full-measure subset.")),
                    Paragraph(Text(
                        "The first readout moment on the near band is O(1/L). "
                        + "Relative variation within a logarithmic cell is O(d), giving "
                        + "absolute distortion O(L^(−3)). The inverse-square range "
                        + "bound gives near sector-time distortion O((log H)/(mH³)). "
                        + "By the budget hypothesis this is o(exp(−L)/L). Above R, "
                        + "apply the critical joint theorem with m sites. The exponential "
                        + "budget dominates the third share needed for the O(L³) log cells "
                        + "and the critical outer budget. The two disjoint height ranges "
                        + "assemble into one assignment with the required strict supports."))),
                DescribeRole.Theorem))));
}
