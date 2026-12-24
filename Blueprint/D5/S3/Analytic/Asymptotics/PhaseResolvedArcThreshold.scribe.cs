using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class PhaseResolvedArcThresholdDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/PhaseResolvedArcThreshold";
    private const string Digest = "Exponential phase moments force a sharp arc and a three-point equality support.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Sharp arc threshold for two phase-resolved returns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("phase-resolved-arc-threshold"),
                DeclarationHandle.Create(Gid + ".phase_resolved_arc_threshold"),
                H("The first complex moment determines the minimum arc"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let z=x+iy with x²+y²<1. A finite unit-circle spectrum with "
                        + "first moment z, second moment z² and real coordinates at least c "
                        + "requires c≤(x−√(1−y²))/2. Conversely, a three-slot spectrum "
                        + "exists whenever this bound holds.")),
                    Paragraph(Text(
                        "Weight each point by its original weight times its real coordinate "
                        + "minus c. This new weight has total L=x−c and complex moment "
                        + "Lz+(1−|z|²)/2. Its squared-distance sum is nonnegative and "
                        + "gives the cutoff. At equality, every occupied point lies at "
                        + "real part c or equals the interior point z−2c.")),
                    Paragraph(Text(
                        "At the cutoff d=(x−√(1−y²))/2, the construction uses "
                        + "the coordinates (√(1−y²),y) and (d,±√(1−d²)). "
                        + "The center weight matches the first real moment and the split "
                        + "between the edges matches the first imaginary moment."))),
                DescribeRole.Theorem))));
}
