using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Permutations;

internal sealed class LinFuPermutationsRecordStatisticsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum split gives exact recurrences for records and adjacent ascents.",
        H("Records across the minimum split"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-permutations-record-statistics"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Permutations/RecordStatistics.plain_rmaxAbove_splice"),
                H("Records across the minimum split"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A right maximum from the left factor survives exactly when it exceeds every entry of the right factor. A further cutoff counts only surviving records above it. Right minima, left minima and adjacent ascents have their own splice recurrences."))),
                DescribeRole.Theorem)),
        []));
}
