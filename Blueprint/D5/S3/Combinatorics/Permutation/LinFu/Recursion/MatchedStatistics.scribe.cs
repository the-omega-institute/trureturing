using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Recursion;

internal sealed class LinFuRecursionMatchedStatisticsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The corrected product transports the four permutation statistics through the cut.",
        H("Preservation in the positive-right case"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-recursion-matched-statistics"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Recursion/MatchedStatistics.positive_matches"),
                H("Preservation in the positive-right case"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The recursive invariant includes the first permutation entry as well as the four readouts needed at threshold zero. Relabelling, correcting the right factor and grafting carry these relations through a positive-right cut. The unary case follows by adjoining a new root."))),
                DescribeRole.Theorem)),
        []));
}
