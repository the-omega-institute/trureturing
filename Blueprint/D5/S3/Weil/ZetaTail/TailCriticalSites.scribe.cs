using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class TailCriticalSitesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/TailCriticalSites";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At the critical exponent, equal allowances across logarithmic bands give inverse-height error.",
        H("The site budget at the critical ordinate-tail exponent"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-tail-critical-sites-upper"),
                DeclarationHandle.Create(Gid + ".referenceLaw_tail_critical_sites_upper"),
                H("Upper bound for original sites at the critical exponent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use F(u) = u/(log u)^3 and let μ be PositiveOrdinateLaw.referenceLaw, "
                        + "with the original weights on the source ordinates. For every set S "
                        + "of full μ measure and all sufficiently large H for that set, "
                        + "let Y ≥ log H and take "
                        + "J = ceil(log_2(Y/log H)). A measurable map Q on the real line "
                        + "takes values in at most C Y(1+J)^2+1 sites in S above H. "
                        + "The integral of |F(u) − F(Q(u))| over (H,∞) against μ is "
                        + "at most C/Y. The same positive C works for all S, H and Y "
                        + "in this range.")),
                    Paragraph(Text(
                        "To require original ordinate sites, intersect S with the range of "
                        + "the source ordinates. Each term of the counting measure is "
                        + "supported on that range, and restriction and reweighting "
                        + "preserve its full measure. Apply the bound to the intersection.")),
                    Paragraph(Text(
                        "Write b_j = 2^j log H. Divide each of the first J logarithmic bands "
                        + "(b_j, 2b_j] into left-open, right-closed cells of width at most "
                        + "b_j/[Y(1+J)], ending the last cell at 2b_j. The rounded cell "
                        + "count is at most 2Y(1+J) per band. Each band contributes at most "
                        + "a constant times 1/[Y(1+J)] to the error. Use one allowed anchor "
                        + "on the strict outer tail above exp(b_J) with error bounded by a "
                        + "constant times 1/Y. For J = 0, the anchor covers (H,∞)."))),
                DescribeRole.Theorem))));
}
