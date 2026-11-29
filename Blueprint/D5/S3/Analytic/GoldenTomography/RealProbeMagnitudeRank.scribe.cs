using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class RealProbeMagnitudeRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A purely imaginary change of phase can change rank while preserving real probe readings and entry magnitudes.",
        H("Quadratic readings with real port vectors"),
        Blocks(Describe.Lean(
            DescribeId.Create("real-probe-magnitude-rank-obstruction"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/RealProbeMagnitudeRank."
                + "real_probe_magnitude_rank_obstruction"),
            H("Real probes and magnitudes leave residue rank undetermined"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The changed pair of off-diagonal entries is purely imaginary and skew-symmetric. "
                + "It contributes zero to every quadratic reading on a real port vector. Both "
                + "residues have the same squared magnitude at each entry. Their determinants "
                + "are zero and one over 16384. The unnormalized vector with components 1 and i "
                + "on the affected ports gives readings one eighth and three eighths."))),
            DescribeRole.Theorem))));
}
