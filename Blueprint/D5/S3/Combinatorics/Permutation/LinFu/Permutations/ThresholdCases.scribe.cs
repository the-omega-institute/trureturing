using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Permutations;

internal sealed class LinFuPermutationsThresholdCasesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The local thresholds take their exact values in the split cases.",
        H("Threshold cases of the minimum split"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-permutations-threshold-cases"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Permutations/ThresholdCases.joinMin_rmaxAbove_of_right_nonempty"),
                H("Threshold cases of the minimum split"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the right factor is nonempty, the rightmost records above the cutoff are its own records and the left records exceeding both cutoffs. When it is empty, reduce to the left factor and account for the new final minimum."))),
                DescribeRole.Theorem)),
        []));
}
