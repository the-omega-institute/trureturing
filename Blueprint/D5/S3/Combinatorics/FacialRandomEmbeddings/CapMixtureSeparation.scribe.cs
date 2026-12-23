using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class CapMixtureSeparationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The deficit-ten physical cap law is separated from coin mixtures at order one over m",
        H("The deficit-ten physical cap law is separated from coin mixtures at order one over m"), Blocks(
            Paragraph(Text("The anchored third-moment bound is the finite Cauchy–Schwarz inequality applied to the weighted first, second and third powers. For a>0 and a²≤b≤a, the normalized two-point mixture with weight a²/b at b/a and the rest at zero attains b²/a.")),
            Describe.Lean(DescribeId.Create("capped-block-coin-gap"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.block_margin"),
                H("Three disjoint cap blocks force an inverse-linear error"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The scalar estimate assumes the stated first and second cap block marginals and zero target triple mass. The target inclusion-exclusion and event-to-total-variation attachment are written. The frozen pinned mask weights and total give the all-zero coin distance 207/[64(m+2)], furnishing the matching inverse-linear upper rate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("capped-finite-coin-block-separation"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.finite_coin_block_separation"),
                H("Finite mixtures of independent coins have an inverse-linear block-event gap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For m ≥ 6 sites take three disjoint blocks of size floor(m/3). Given finite nonnegative mixture weights and coin probabilities in [0,1], their block-hit probabilities are 1−(1−p)^l. If the errors for a hit in the first block, hits in both the first two blocks, and hits in all three blocks are at most e relative to the stated cap marginals, the finite mixture obeys e ≥ 1/(288m). This proves the coin-mixture moment premise from the actual block-hit probability of each component."))), DescribeRole.Theorem))));
}
