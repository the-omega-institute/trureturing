using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class CapMixtureSeparationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The deficit-ten physical cap law is separated from coin mixtures at order one over m",
        H("The deficit-ten physical cap law is separated from coin mixtures at order one over m"), Blocks(
            Describe.Lean(DescribeId.Create("capped-coin-mixture-third-lower-bound"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.third_lower_bound"),
                H("The anchored third-moment separator is sharp"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonnegativity of x(x−b/a)^2 forces the lower bound b squared over a; a two-point mixture attains it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("capped-block-coin-gap"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.block_margin"),
                H("Three disjoint cap blocks force an inverse-linear error"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The scalar estimate assumes the stated first and second cap block marginals and zero target triple mass. The target inclusion-exclusion and event-to-total-variation attachment are written. The all-zero coin gives the matching inverse-linear upper rate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("capped-finite-coin-block-separation"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.finite_coin_block_separation"),
                H("Finite mixtures of independent coins have an inverse-linear block-event gap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For m ≥ 6 sites take three disjoint blocks of size floor(m/3). Given finite nonnegative mixture weights and coin probabilities in [0,1], their block-hit probabilities are 1−(1−p)^l. If the three block-event errors relative to the stated cap marginals are at most e, the finite mixture obeys e ≥ 1/(288m). This proves the coin-mixture moment premise from the actual block-hit probability of each component."))), DescribeRole.Theorem))));
}
