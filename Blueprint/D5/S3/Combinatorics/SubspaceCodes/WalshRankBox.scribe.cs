using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class WalshRankBoxDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact ordered rank-width repair by a tagged median",
        H("Exact ordered rank-width repair by a tagged median"), Blocks(
            Describe.Lean(DescribeId.Create("walsh-rank-box-optimum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WalshRankBox.ordered_rank_box_optimum"),
                H("A verified median split computes and attains the ordered box optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pool the top lower endpoints and the bottom upper endpoints with distinct tags, preserving equal-weight multiplicities. The upper-half sum minus the bottom upper-endpoint sum is the exact attainable width. The clamped vector attains that width, and every ordered competitor with a separating cutoff has at least that width. The external finite-sorting construction of the median split is documented separately."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("walsh-rank-box-swap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WalshRankBox.swap_crossed"),
                H("An inverted coordinate pair can be swapped while keeping both box constraints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When both box endpoints are in the same order, swapping crossed coordinate values preserves membership. This local exchange is the ingredient used in the written sorting reduction."))), DescribeRole.Theorem))));
}
