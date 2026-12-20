using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanTreeReadoutsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tree and stream readouts agree for leaf and threshold statistics.",
        H("Readouts of the expansion word"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-tree-readouts"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeReadouts.streamToTree_lastDepth"),
                H("Readouts of the expansion word"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The label of a leaf is recovered at the step retiring its slot. The increasing chain determined by the rightmost active slot gives the rightmost path and hence the depth and parent of the largest label."))),
                DescribeRole.Theorem)),
        []));
}
