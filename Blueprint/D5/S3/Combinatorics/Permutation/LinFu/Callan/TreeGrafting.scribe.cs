using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanTreeGraftingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relabelling and right grafting of Callan trees preserve the required tree structure.",
        H("Labelled grafting and cutting"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-tree-grafting"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeGrafting.labelledProductEquiv"),
                H("Labelled grafting and cutting"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Detach the final branch at the root to recover ordered factors. The factors record their label sets, increasing paths and leaf orders. Grafting recovers the original tree, including the comparison between the two leaf lists."))),
                DescribeRole.Definition)),
        []));
}
