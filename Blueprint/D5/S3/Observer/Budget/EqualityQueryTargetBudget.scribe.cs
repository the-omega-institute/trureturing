using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Budget;

internal sealed class EqualityQueryTargetBudgetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact equality query budget for recovering a target label is the candidate count minus the largest target fiber.",
        H("Equality queries for a target label"),
        Blocks(
            Describe.Lean(DescribeId.Create("equality-query-target-budget"),
                DeclarationHandle.Create("D5/S3/Observer/Budget/EqualityQueryTargetBudget.budget_iff"),
                H("Exact target recovery budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The unknown state belongs to a finite candidate set. Each query asks whether the state equals a chosen center. A deterministic policy can stop early, repeat centers, and query outside the candidate set. It recovers the target label when states with the same transcript have the same label. The budget counts every query made on a candidate state.")),
                    Paragraph(Text("The least budget is the candidate count minus the largest number of candidates sharing a target label. The same minimum holds for a fixed batch. On the empty set the maximum fiber size and the budget are both zero.")),
                    Paragraph(Text("For the lower bound, keep the no branch whenever a candidate remains on it. Each such query removes at most one candidate. If no candidate would remain on that branch, the surviving set already consists of the queried point. The resulting nonempty set lies in one transcript fiber and therefore in one target fiber.")),
                    Paragraph(Text("For attainment, query the complement of a largest target fiber. A positive answer determines the state. If every answer is negative, the state lies in the chosen fiber and its target label is determined. The adaptive witness uses the existing early-stopping equality scan with one representative of the omitted fiber as its last entry. Every omitted candidate follows that representative’s path."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Observer/Budget/EqualityQueryScheduleNormalForm"))
        ]));
}
