using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class WalshRankDeficitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact localization of the weighted Walsh rank deficit",
        H("Exact localization of the weighted Walsh rank deficit"), Blocks(
            Describe.Lean(DescribeId.Create("weighted-walsh-adjacent-rank-localization"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WalshRankDeficit.exact_rank_localization"),
                H("Only the active rank and its two adjacent ranks contribute"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the unchanged literal unequal-weight Walsh response with deletion, once the active support is a complete rank, every distant parity site has zero contribution. The deficit is the exact sum of the upward and downward plateau excursions on the active rank and the two adjacent-rank losses."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-walsh-directional-deficit"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WalshRankDeficit.directional_rank_deficit"),
                H("Incidence counting bounds the two losses separately"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A lower neighbor is charged only to upward excursions and an upper neighbor only to downward excursions. The actual Boolean valences yield an asymmetric two-sided bound, including ranks zero and the full rank. The theorem assumes a complete active rank and does not classify near-optimal quantum routing."))), DescribeRole.Theorem))));
}
