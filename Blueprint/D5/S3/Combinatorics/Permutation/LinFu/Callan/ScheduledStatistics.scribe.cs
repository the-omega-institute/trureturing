using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanScheduledStatisticsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scheduling the two factors gives the threshold statistic of the graft.",
        H("Weighted schedules of the two factors"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-slot-split"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics.readSlot"),
                H("Slots in the factor schedule"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Find the active tree with the given label. Return its one-based slot, the number of its children and the forest obtained by replacing the tree by those children. In a concatenation, right slots have an offset equal to the left forest length."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("lin-fu-callan-scheduled-statistics"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics.weight_append"),
                H("Weighted schedules of the two factors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Associate expansion operations to their labels in a sorted schedule. The weights depend on the label cutoff and the chosen slot. The split formula tracks exactly which expansions belong to each factor."))),
                DescribeRole.Theorem)),
        []));
}
