using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class SectorTimeGapPartitionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Interpolation/SectorTimeGapPartition";
    private const string Digest =
        "Finite support gaps above a cut improve the ordinary tail distance bound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "noncomputational-analytic-estimate"),
        H("Recovery with finitely many support gaps above a cut"),
        Blocks(
            Describe.Lean(DescribeId.Create("sector-time-recovery-gap-partition"),
                DeclarationHandle.Create(Gid + ".tail_area_le_of_gap_partition"),
                H("Ordinary-tail stability with mass-free gaps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let two probability laws on [a,b] with a > 0 have first-transition survival functions "
                        + "differing by at most ε on [a,b]. The survival function of a law Q at t is "
                        + "the integral of max(1 − t/x, 0) against Q. Choose c in [a,b] and "
                        + "a nondecreasing partition of [c,b] with N intervals. Both laws give "
                        + "zero mass to the interior of each interval. Atoms may occur at the knots.")),
                    Paragraph(Text(
                        "The integral over [a,b] of the absolute difference of the strict upper tails "
                        + "is at most (c−a)ε + c √((c−a) (2ε/a)) + 2 N b ε.")),
                    Paragraph(Text(
                        "On [a,c], the energy bound for the inverse-weighted tails and Cauchy–Schwarz control the "
                        + "integral of their absolute difference. Above c the survival difference is "
                        + "affine on each gap. On a gap [l,r), its endpoint values bound the ordinary-tail area by (l+r)ε. "
                        + "The ordinary tail is the survival function plus the threshold times the "
                        + "inverse-weighted tail. Integrating this identity as an inequality gives "
                        + "the asserted bound."))),
                DescribeRole.Theorem))));
}
