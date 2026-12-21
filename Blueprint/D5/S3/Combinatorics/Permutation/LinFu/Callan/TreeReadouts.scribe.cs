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
                Blocks(Paragraph(Text("At positive order, a leaf label is recovered at the step retiring its slot. The increasing chain along the rightmost branch gives the depth and parent of the largest label. At order zero the root is the only leaf, has label zero and has no parent."))),
                DescribeRole.Theorem)),
        []));
}
