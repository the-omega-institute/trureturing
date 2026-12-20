using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanTreesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Legal expansion streams and labelled Callan trees are equivalent.",
        H("Trees and their expansion words"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-trees"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/Trees.streamTreeEquiv"),
                H("Trees and their expansion words"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A Callan tree has labels 0 through n, labels increasing away from its root and leaves increasing from left to right. The legal expansion word lists the slots for inserting labels in increasing order. Encoding and decoding are inverse at each order."))),
                DescribeRole.Definition)),
        []));
}
