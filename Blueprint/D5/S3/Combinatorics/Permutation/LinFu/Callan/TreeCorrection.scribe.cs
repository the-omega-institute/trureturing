using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanTreeCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transporting stream correction to trees gives a leaf-preserving threshold equivalence.",
        H("Transport of the weighted tree statistic"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-tree-correction"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeCorrection.treeThresholdEquiv_stat"),
                H("Transport of the weighted tree statistic"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transport the correction on expansion words to Callan trees. For s < m it converts the source weighted count C into the target count D at the same threshold. The leaf count is preserved, and at threshold zero the underlying tree is unchanged."))),
                DescribeRole.Theorem)),
        []));
}
