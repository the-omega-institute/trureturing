using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Permutations;

internal sealed class LinFuPermutationsAscentThresholdsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ascent-top thresholds constrain the two factors across the minimum split.",
        H("Transport of ascent thresholds"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-permutations-ascent-thresholds"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Permutations/AscentThresholds.ascentsAbove_restore_iff"),
                H("Transport of ascent thresholds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a restored alphabet, count the labels at or below the global cutoff. An ascent top exceeds that cutoff precisely when its local rank exceeds the resulting count."))),
                DescribeRole.Theorem)),
        []));
}
