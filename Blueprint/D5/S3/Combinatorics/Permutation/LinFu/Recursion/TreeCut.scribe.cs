using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Recursion;

internal sealed class LinFuRecursionTreeCutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum split and the canonical Callan cut have the same underlying cut data.",
        H("A common alphabet cut"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-recursion-tree-cut"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Recursion/TreeCut.treeCutEquiv"),
                H("A common alphabet cut"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive order the permutation and the Callan tree admit the same ordered alphabet split. The tree direction recovers it by detaching the rightmost root branch. In each direction a dependent sum over these cuts retains the precise threshold fiber."))),
                DescribeRole.Definition)),
        []));
}
