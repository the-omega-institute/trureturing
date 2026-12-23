using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class TailCriticalSitesLowerDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/TailCriticalSitesLower";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The critical absolute distortion has an inverse-square lower bound for every fixed budget multiple.",
        H("The necessary site budget at the critical ordinate-tail exponent"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-tail-critical-sites-lower"),
                DeclarationHandle.Create(Gid + ".referenceLaw_tail_critical_sites_lower"),
                H("Lower bound under a fixed multiple of the critical budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive κ and K and the readout F(x) = x/(log x)^3. "
                        + "For all sufficiently large L, take H = exp(κL). Every measurable "
                        + "assignment Q to a finite set of at most K L²(log L)² real sites "
                        + "strictly above H has integral of |F(x) − F(Q(x))| over (H,∞) "
                        + "at least C/L² against PositiveOrdinateLaw.referenceLaw. The "
                        + "constant C is positive and may depend on κ and K.")),
                    Paragraph(Text(
                        "For the logarithmic band (b,2b], its core (5b/4,7b/4] has "
                        + "readout-weighted mass at least a constant times 1/b. Use "
                        + "the cumulative zero count to bound the weighted mass of short "
                        + "relative windows. This retains an exponentially small residual "
                        + "from the discrete ordinate count. A site outside the band "
                        + "stays separated from the core. Remove the windows around the "
                        + "m sites inside the band and use the absolute readout difference "
                        + "on the remaining core. The band contributes at least a constant "
                        + "times 1/(b+m+1).")),
                    Paragraph(Text(
                        "The dyadic bands are disjoint and share the same site budget. "
                        + "Cauchy–Schwarz sums their contributions. There are order log L "
                        + "bands with sum of starting heights of order L². The site budget "
                        + "absorbs the exponential count residual. This proves necessity "
                        + "of the logarithmic factor for vanishing normalized absolute "
                        + "distortion. The result applies to original ordinate sites as a "
                        + "special case."))),
                DescribeRole.Theorem))));
}
