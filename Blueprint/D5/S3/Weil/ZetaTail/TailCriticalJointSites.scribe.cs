using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class TailCriticalJointSitesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/TailCriticalJointSites";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One finite assignment controls both the critical ordinate readout and the sector-time error.",
        H("Joint approximation at the critical ordinate cutoff"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-tail-critical-sites-joint"),
                DeclarationHandle.Create(Gid + ".referenceLaw_tail_critical_sites_joint"),
                H("Joint error bounds under a diverging site budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let L tend to infinity, put H = exp(L/3) and ε = exp(−L), and fix "
                        + "a > 0 and B. Use the readout F(u) = u/(log u)^3 and sector time "
                        + "w(u) = a sqrt(1+B²/u²) on the positive ordinates. If the natural "
                        + "site budget n(L) divided by L²(log L)² tends to infinity, then "
                        + "for every δ > 0 and all sufficiently large L a single measurable "
                        + "assignment Q uses at most n(L) sites strictly above H in any fixed "
                        + "full-reference-measure allowed set. Under the original reference "
                        + "law on the strict tail, the integral of |F(u) − F(Q(u))| is at most "
                        + "δ/L² and the integral of |w(u) − w(Q(u))|/max(w(u),w(Q(u))) is "
                        + "at most δε/L. The range of the source ordinates has full reference "
                        + "measure by the counting-measure definition, restriction and reweighting.")),
                    Paragraph(Text(
                        "Split at R = HL. The left-open, right-closed log mesh on (H,R] has "
                        + "width at most d = 1/[L² log L] and uses original representatives "
                        + "with the same cell label. Apply the critical grid above R with "
                        + "Y = L² min(L,sqrt(n/[L²(log L)²])). The near part contributes at "
                        + "most a constant times d/log H to absolute distortion, and the "
                        + "outer grid contributes at most a constant times 1/Y. Replacing a "
                        + "point by a site in the same near cell costs at most B²d/H² in "
                        + "relative sector time. The sector-time range above R costs at "
                        + "most B²/(2R²). Multiply those bounds by the strict reference "
                        + "tail masses at H and R. The mass upper estimate gives an "
                        + "integrated error bounded by a constant times B²ε/(L log L).")),
                    Paragraph(Text(
                        "The near mesh uses O(L²(log L)²) sites. The critical outer "
                        + "grid adds O(Y(log L)²) sites. Because the normalized budget "
                        + "diverges and Y/L² tends to infinity, the two grids together meet "
                        + "the budget and both precision requirements.")),
                    Paragraph(Text(
                        "For positive B, let μ be the restriction of the reference law to "
                        + "(H,∞), with its original mass. Push μ along v ↦ (w(v), w(Q(v))). "
                        + "The marginals are the pushforwards of μ by w and w composed with Q. "
                        + "Both use the readout F composed with the inverse u = aB/sqrt(w²−a²) "
                        + "on the sector-time image. For fixed cap Δ and nonnegative part budgets, "
                        + "apply JointSurvivalReadout.same_tolerance to the two homogeneous "
                        + "zero-signed-mass values at ε. Let D and C be Δ times the ordinate "
                        + "readout and relative sector-time distortion integrals, respectively. "
                        + "The bound εD/(ε+C) + CM/(ε+C) is at most D + (C/ε) M, where M is Δ times the "
                        + "larger first absolute readout moment. The strict source moment is "
                        + "O(1/L), and the target moment is bounded by the source moment plus "
                        + "the absolute distortion, so M is O(1/L). Together D = o(L⁻²) and "
                        + "C = o(ε/L) give a value difference of o(L⁻²). A prescribed external "
                        + "residual and cutoffs below exp(L/3) require their own estimates."))),
                DescribeRole.Theorem))));
}
