using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanLabelRanksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered label ranks describe the factors of a Callan tree cut.",
        H("Ranking tree labels"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-label-ranks"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/LabelRanks.relabelEquiv"),
                H("Ranking tree labels"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sorted label set indexes an increasing relabelling of the tree. Ranking every label reverses the relabelling. The factors keep their root and last-leaf structure, and the cuts on first leaves translate to rank inequalities."))),
                DescribeRole.Definition)),
        []));
}
