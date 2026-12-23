using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.ExactFour;

internal sealed class BudgetSevenDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact four-adjacency excess for joins with one universal vertex.",
        H("Exact four-adjacency excess"),
        Blocks(
            Result("excessValues_isGreatest_seven", "four-adjacency-budget-seven-maximum",
                "The largest feasible excess at budget seven is three",
                "A seven-element generator limits the graph to at most ten vertices. At order ten, the checked join masks guarantee that some vertex can be deleted from the full generator. Smaller bases satisfy the bounds for sizes five and six. An order-nine graph attains excess three."),
            Result("E4_eq", "four-adjacency-exact-excess-formula",
                "The exact supremum at every budget",
                "For finite nonempty simple graphs whose join admits a four-adjacency generator, the feasible set is nonempty exactly from budget five. The supremum is zero for the empty feasible set below five. It is one, two and three at budgets five, six and seven, respectively. From budget eight it is one plus the integer quotient of the budget by two.")),
        []));

    private static DocumentBlock Result(string name, string id, string heading, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
