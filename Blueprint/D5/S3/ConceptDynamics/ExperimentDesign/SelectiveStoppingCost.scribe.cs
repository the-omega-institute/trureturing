using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.ExperimentDesign;

internal sealed class SelectiveStoppingCostDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A stopping budget can separate a specified point from designated survivors exactly when it can pay for the full observation class of that point at an allowed separating time.",
        H("Selective Stopping by Current Observation"),
        Blocks(
            Describe.Lean(DescribeId.Create("selective-stop-signal"),
                DeclarationHandle.Create(Owner + "Hit"), H("Stop signal at an allowed time"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A signal is true when the clock lies in the closed interval and the rule returns true for the point's current observation. Each time may have its own observation type."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("selective-stop-first"),
                DeclarationHandle.Create(Owner + "firstStop"), H("First stop or survival"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first true signal stops the point. A point with no true signal receives the horizon plus one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("selective-stop-paid"),
                DeclarationHandle.Create(Owner + "paid"), H("Cost of stopping"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A point pays the cost at its first stopping time. Survival has zero cost."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("selective-stop-budget"),
                DeclarationHandle.Create(Owner + "feasible_iff"), H("Exact budget criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On a finite carrier, the costs may vary across points. For each point, costs are nonnegative and nonincreasing on the allowed interval. Their values lie in an additive commutative monoid with a preorder preserved by addition.")),
                    Paragraph(Text("When the specified point first stops, every member of its current observation class has received the same stop signal. Members already stopped pay at least what they would pay at this time. Those still active stop now. Every designated survivor must have a different observation. Summing the class costs gives the necessary budget.")),
                    Paragraph(Text("Conversely, signal stop only at the separating time and only on that observation class. Every member of the class pays exactly the proposed cost at that time. All other points survive, including every designated survivor. Observations may vary arbitrarily across times."))),
                DescribeRole.Theorem))));
}
