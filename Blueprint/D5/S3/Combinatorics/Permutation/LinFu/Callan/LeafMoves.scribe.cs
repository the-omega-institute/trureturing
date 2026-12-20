using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanLeafMovesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Leaf moves transport legal slot words and their bounds.",
        H("Inverse leaf moves"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-leaf-moves"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/LeafMoves.move_restore"),
                H("Inverse leaf moves"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Move the leaf run at the threshold to the end of the expansion word. The inverse reads the minimum slack of the internal suffix to recover the length of the moved run. The legality and split hypotheses specify where the run can be removed and reinserted."))),
                DescribeRole.Theorem)),
        []));
}
