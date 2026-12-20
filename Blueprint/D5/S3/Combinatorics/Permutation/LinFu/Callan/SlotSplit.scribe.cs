using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanSlotSplitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The canonical cut identifies left and right expansion slots.",
        H("Slots in the factor schedule"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-slot-split"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/SlotSplit.readSlot"),
                H("Slots in the factor schedule"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Find the active tree with the given label. Return its one-based slot, the number of its children and the forest obtained by replacing the tree by those children. In a concatenation, right slots have an offset equal to the left forest length."))),
                DescribeRole.Definition)),
        []));
}
