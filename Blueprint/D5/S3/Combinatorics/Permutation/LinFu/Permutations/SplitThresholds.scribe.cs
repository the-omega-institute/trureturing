using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Permutations;

internal sealed class LinFuPermutationsSplitThresholdsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The global ascent-top constraint translates to local rank thresholds.",
        H("Ascents in a joined permutation"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-permutations-split-thresholds"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Permutations/SplitThresholds.joinMin_ascentsAbove_iff"),
                H("Ascents in a joined permutation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The permutation joined at one has all ascent tops strictly above the cutoff exactly when both internal factors obey the appropriate rank cut and the new ascent from one into a nonempty right factor also obeys it."))),
                DescribeRole.Theorem)),
        []));
}
