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
                        "Use F(u) = u/(log u)^3. For every full-measure set S and all "
                        + "sufficiently large H for that set, let Y ≥ log H and take "
                        + "J = ceil(log_2(Y/log H)). A measurable map on the real line "
                        + "takes values in at most C Y(1+J)^2+1 sites in S above H. "
                        + "Its absolute distortion on the strict tail is at most C/Y "
                        + "under the original reference measure. The same C works for "
                        + "all S, H and Y in this range.")),
                    Paragraph(Text(
                        "Give the band beginning at b_j a logarithmic width "
                        + "b_j/[Y(1+J)]. The rounded cell count is at most 2Y(1+J) "
                        + "per band. Each band contributes at most a constant times "
                        + "1/[Y(1+J)] to the error. The strict outer tail contributes "
                        + "at most a constant times 1/Y through one allowed anchor. "
                        + "When J = 0, the anchor covers the strict tail."))),
                DescribeRole.Theorem))));
}
