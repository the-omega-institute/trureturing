using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CleanHandshake;

internal sealed class CleanHandshakeCubicRepairDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/CleanHandshake/CubicRepair.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A clean schedule using at most half the order plus the repair count.",
        H("Finite glove repair"),
        Blocks(
            Node("glove-costs", "Attainable glove costs", "gloveCosts",
                "A cost is attained when some schedule of the given finite simple graph has a clean trace and uses exactly that many physical gloves.", DescribeRole.Definition),
            Node("glove-number", "Least glove cost", "gloveNumber",
                "The glove number is the infimum of all attainable clean schedule costs.", DescribeRole.Definition),
            Node("crosses", "Crossing edge", "Crosses",
                "An unordered pair crosses a set if exactly one endpoint belongs to it.", DescribeRole.Definition),
            Node("repair-edges", "Repair edges", "repairEdges",
                "The repair edges are the original graph edges that cross the cut and lie outside the selected subgraph.", DescribeRole.Definition),
            Node("clean-schedule", "Clean schedule with a repair phase", "exists_clean_schedule_bisection_repair",
                "For finite equal halves X and its complement, let M be a subgraph that is a matching of crossing edges. There is a schedule on the original graph with a clean trace and cost at most the cardinality of X plus the number of repair edges. Every retained edge precedes every repair edge. Extend M to a pairing of the halves, allocate a glove per pair, perform within-X moves, matched crossings, and within-complement moves in order, then use one distinct fresh glove for each repair edge.", DescribeRole.Theorem),
            Node("repair-bound", "Finite repair inequality", "gloveNumber_le_bisection_repair",
                "For a finite simple graph with an equal bisection and a crossing matching, the glove number is at most half the order plus the number of crossing graph edges outside the matching. The constructed clean schedule covers each original edge exactly once.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string name, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/byrne2026cleanhandshake")),
            Blocks(Paragraph(Text(prose))), role);
}
