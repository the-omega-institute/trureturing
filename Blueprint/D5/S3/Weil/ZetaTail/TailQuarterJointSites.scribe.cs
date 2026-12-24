using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class TailQuarterJointSitesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/TailQuarterJointSites";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact preservation of low ordinates and a common refinement above them control both strict-tail errors.",
        H("The joint site budget at and below the quarter cutoff"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-tail-quarter-sites-joint-upper"),
                DeclarationHandle.Create(Gid + ".referenceLaw_tail_quarter_sites_joint_upper"),
                H("A sufficient budget from exact preservation and two grids"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix 0 < κ ≤ 1/4, a > 0 and real B. If n(L)/(exp(L/4)L^(5/4)) "
                        + "tends to infinity, then for each δ > 0 and all sufficiently large L "
                        + "one measurable assignment to at most n(L) sites achieves absolute readout "
                        + "distortion at most δ/L² and integrated relative sector-time distortion "
                        + "at most δ exp(−L)/L. The sites lie in a prescribed measurable set "
                        + "of full reference measure and above H = exp(κL). Both integrals "
                        + "use the original restricted reference measure on (H, ∞). "
                        + "The readout is u/(log u)^3 and the relative time error divides "
                        + "the absolute difference in a sqrt(1+B²/u²) by the larger time.")),
                    Paragraph(Text(
                        "Keep the actual allowed ordinates in (H,R] fixed, with "
                        + "R = exp(L/4)L^(1/4). The cumulative count bounds their number by "
                        + "O(R log R). On (R,exp(L/3)] use the common refinement of "
                        + "logarithmic cells of width L^(−2) and equal cells in R²/u². "
                        + "Above exp(L/3) use the critical joint theorem. The three ranges "
                        + "give a single measurable assignment. The identity R⁴ = exp(L)L "
                        + "converts the middle-band sector estimate to the required scale."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-tail-quarter-sites-joint-iff"),
                DeclarationHandle.Create(Gid + ".referenceLaw_tail_quarter_sites_joint_iff"),
                H("Sharpness under mean-spacing separation of the actual ordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Suppose a, B > 0 and some s > 0 gives, for every sufficiently large R, "
                        + "at least s R log R distinct actual ordinates in (R,2R] with "
                        + "pairwise distance at least 1/log R. Then the joint errors above "
                        + "are attainable exactly when n(L)/(exp(L/4)L^(5/4)) tends to "
                        + "infinity. The allowed set can be any set of full reference measure "
                        + "because it contains a measurable set of full reference measure.")),
                    Paragraph(Text(
                        "If the ratio is bounded on an unbounded set of L, take "
                        + "R = A exp(L/4)L^(1/4) for a sufficiently large fixed A. Each site "
                        + "can be near at most one separated ordinate. A positive fraction "
                        + "remain far from all sites, and each has mass bounded below by "
                        + "a constant times R^(−2). The sector-time cost at each such "
                        + "ordinate is bounded below by a constant times R^(−3)/log R. "
                        + "Summing gives a positive multiple of R^(−4), excluding the "
                        + "required sector-time rate. The separation is a hypothesis of "
                        + "this formal result."))),
                DescribeRole.Theorem))));
}
