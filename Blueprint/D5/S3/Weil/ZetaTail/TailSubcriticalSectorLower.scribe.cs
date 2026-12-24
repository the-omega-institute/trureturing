using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class TailSubcriticalSectorLowerDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/TailSubcriticalSectorLower";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bounded site budget below the critical cutoff leaves a positive sector-time distortion.",
        H("The necessary site budget below the critical ordinate cutoff"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-tail-subcritical-sector-lower"),
                DeclarationHandle.Create(Gid + ".referenceLaw_tail_subcritical_sector_lower"),
                H("Relative sector-time distortion under a fixed budget multiple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix 1/4 < κ < 1/3 and a, B, K > 0. Put H = exp(κL) and "
                        + "w(u) = a sqrt(1 + B²/u²). For all sufficiently large L, a "
                        + "measurable map Q into at most n real sites at or above H, with "
                        + "n ≤ K exp((1 − 3κ)L)L², has integrated relative sector-time "
                        + "distortion at least C exp(−L)/L for some fixed C > 0. The "
                        + "integrand is |w(u) − w(Q(u))|/max(w(u), w(Q(u))) against the "
                        + "original reference law restricted to (H,∞).")),
                    Paragraph(Text(
                        "The strict probability tail expansion supplies mass of order "
                        + "(log H)/H on (H,2H]. Around each site remove a clipped window "
                        + "of radius rH with r proportional to 1/(n+1). The cumulative "
                        + "ordinate count bounds each window mass by a constant times "
                        + "r(log H)/H + (log H)²/H². A fixed fraction of the band mass "
                        + "remains when (n+1)(log H)/H is small. This quantity tends to "
                        + "zero under the stated budget since 4κ − 1 is positive.")),
                    Paragraph(Text(
                        "On the remaining band the reciprocal-square separation is "
                        + "bounded below by a constant times r/H². Rationalizing the "
                        + "square roots gives the corresponding relative sector-time "
                        + "separation for B > 0. Integration gives a lower bound of "
                        + "order (log H)/(H³(n+1)). The budget bound turns this into "
                        + "a positive multiple of exp(−L)/L. The result applies to "
                        + "original ordinate sites and to every joint assignment "
                        + "with an additional readout constraint."))),
                DescribeRole.Theorem))));
}
