using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Permutations;

internal sealed class LinFuPermutationsSplitStatisticsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Restoring the factor alphabets transports the permutation statistics in rank coordinates.",
        H("Statistics of ranked split factors"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-permutations-split-statistics"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Permutations/SplitStatistics.joinMin_rmaxAbove"),
                H("Statistics of ranked split factors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Restoring the factor labels preserves the comparisons within each factor. A right record of the left factor survives the join subject to the right factor's maximum label. In rank coordinates this is a threshold in the restored left alphabet."))),
                DescribeRole.Theorem)),
        []));
}
