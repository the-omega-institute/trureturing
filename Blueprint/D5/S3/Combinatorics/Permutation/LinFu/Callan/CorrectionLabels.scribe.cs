using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanCorrectionLabelsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The threshold correction and its inverse have exact label and slot bounds.",
        H("Equivalence of constrained expansion words"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-correction-labels"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/CorrectionLabels.thresholdEquiv"),
                H("Equivalence of constrained expansion words"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For s < m the source has the exact label bounds imposed by its first leaf and by the final parent. The target has the strict first-leaf bound. The forward field is the threshold correction and the inverse field reverses it."))),
                DescribeRole.Definition)),
        []));
}
