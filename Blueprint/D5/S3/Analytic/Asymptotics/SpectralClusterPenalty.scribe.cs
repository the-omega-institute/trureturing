using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class SpectralClusterPenaltyDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/SpectralClusterPenalty";
    private const string Digest = "Opposite spectral clusters force a quantitative penalty on pair distances.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Pair-distance penalty for opposite spectral clusters"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spectral-cluster-penalty"),
                DeclarationHandle.Create(Gid + ".spectral_cluster_penalty"),
                H("Mass at the far band edge forces a penalty on near-cluster spread"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the finite weights wᵢ be nonnegative and let the frequencies xᵢ "
                        + "lie in [0,1]. A near cluster lies at xᵢ≤h and a far cluster at "
                        + "xⱼ≥1−h with h≤1/2. Let N and F be their masses. Write Mₖ for "
                        + "the kth moment of d=|xᵢ−xⱼ| over ordered near-near pairs, "
                        + "using product weights. Let P be the weighted sum of d⁴(1−d) "
                        + "over all ordered pairs.")),
                    Paragraph(Text(
                        "Then NP≥N(1−h)M₄+(1−2h)⁴FM₁, and "
                        + "N²P³≥(27/4)(1−h)(1−2h)⁸F²M₂³. "
                        + "The inequalities also cover zero near mass and h=1/2.")),
                    Paragraph(Text(
                        "The near-near pairs cost at least (1−h)M₄. Each directed cross block "
                        + "costs at least (1−2h)⁴F∑ᵢwᵢxᵢ over the near indices, since "
                        + "d≥1−2h and 1−d≥xᵢ. Both orientations contribute. "
                        + "The bound d≤xᵢ+xⱼ gives M₁≤2N∑ᵢwᵢxᵢ. "
                        + "Moment interpolation and the cubic weighted arithmetic–geometric mean "
                        + "bound then give the second inequality."))),
                DescribeRole.Theorem))));
}
