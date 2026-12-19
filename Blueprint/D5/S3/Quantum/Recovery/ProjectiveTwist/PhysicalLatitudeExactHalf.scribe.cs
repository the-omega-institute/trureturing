using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PhysicalLatitudeExactHalfDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeExactHalf.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical latitude feasibility and the threshold near balance.",
        H("The physical four-source latitude near balance"), Blocks(
            Describe.Lean(DescribeId.Create("physical-latitude-rank-one-half-slack"),
                DeclarationHandle.Create(Prefix + "rank_one_half_certificate"),
                H("The actual two-spinor companion realizes one half with rank-one slack"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write the source latitude as (1−s)/2. For s²≤1/2 the two spinor rows define a normalized two-component vector at each site, and their calibrated slack equal to one half of a unit-coordinate vector's outer product. The shared calibrated matrix is the one built from the original source Gram."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-latitude-cubic-envelope"),
                DeclarationHandle.Create(Prefix + "central_threshold_bounds"),
                H("A cubic lower bound and the literal one-half upper bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For 3/8≤b≤5/8 put s=|1−2b|. The actual feasible threshold has infimum between 1/2−s³(2−s)/(1−s)² and 1/2. The lower proof uses Fourier tests on each actual companion Gram. The upper proof gives a literal two-spinor witness. The difference from one half is of cubic order or smaller throughout this band."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-latitude-exact-balance"),
                DeclarationHandle.Create(Prefix + "balanced_exact"),
                H("At balance exactly the thresholds at least one half are feasible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The lower bound at b=1/2 and the half witness give both implications. Raising the threshold adds a positive constant matrix to the calibrated slack."))),
                DescribeRole.Theorem))));
}
