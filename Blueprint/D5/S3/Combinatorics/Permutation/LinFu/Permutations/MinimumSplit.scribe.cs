using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Permutations;

internal sealed class LinFuPermutationsMinimumSplitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cutting at one gives invertible ordered factors and the constraints on their two alphabets.",
        H("Recovery from the minimum split"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-permutations-minimum-split"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Permutations/MinimumSplit.joinMin_splitMin"),
                H("Recovery from the minimum split"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cut a permutation at one. Retain the disjoint factor alphabets and standardize each factor. The split data include the cross-factor ascent condition. Restoring the alphabets and reinserting one recovers the permutation."))),
                DescribeRole.Theorem)),
        []));
}
