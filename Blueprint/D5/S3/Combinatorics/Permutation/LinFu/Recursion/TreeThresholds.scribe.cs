using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Recursion;

internal sealed class LinFuRecursionTreeThresholdsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The global tree threshold translates to the local cut conditions.",
        H("Local rank thresholds in a tree cut"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-recursion-tree-thresholds"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Recursion/TreeThresholds.rankedFiber"),
                H("Local rank thresholds in a tree cut"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a cut with a nonempty right permutation factor, the global bounds translate to two local first-leaf conditions on the tree factors. The resulting fiber is equivalent to the product with these rank conditions."))),
                DescribeRole.Definition)),
        []));
}
