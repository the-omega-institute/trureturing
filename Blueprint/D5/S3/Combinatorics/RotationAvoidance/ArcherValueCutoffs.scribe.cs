using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherValueCutoffsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Runs of low and high values, together with the return edge, determine the decreasing patterns of lengths three and four in a value shuffle.",
        H("Successor cutoffs for two increasing value intervals"),
        Blocks(
            Node("value-interval-side", "Low and high positions", "valueIntervalSide",
                "A position has side zero when its label is strictly below the value cut and side one when its label is at or above the cut. Call these positions low and high, respectively.", DescribeRole.Definition),
            Node("ordinary-value-edge", "An edge between specified sides", "OrdinaryValueIntervalEdge",
                "An ordinary edge starts at a position before the last and joins it to the next position. Its type gives the sides of its source and destination in that order.", DescribeRole.Definition),
            Node("noninitial-long-low-run", "A long low run after a high position", "HasNoninitialLongLowRun",
                "Some adjacent pair of low positions has a high position earlier in the word. A terminal low run qualifies when it has length at least two and follows a high position.", DescribeRole.Definition),
            Node("nonfinal-long-high-run", "A long high run before a later high run", "HasNonfinalLongHighRun",
                "Some adjacent pair of high positions is followed by a low position and then a high position. The low position separates the run containing the pair from a later high run.", DescribeRole.Definition),
            Node("ordinary-triple-types", "The two types of ordinary decreasing triples", "decreasing_ordinary_valueInterval_triple_iff",
                "Assume each value interval appears in increasing order, and let a, b, c be three nonfinal positions. Their source labels increase and their successor labels decrease in that order exactly in two cases. "
                + "Their edge types are low-to-high, low-to-low, high-to-low with a and c before b, or low-to-high, high-to-high, high-to-low with b before both a and c.", DescribeRole.Theorem),
            Node("ordinary-triple-runs", "Runs that give an ordinary decreasing triple", "exists_decreasing_ordinary_valueInterval_triple_iff",
                "In a value shuffle beginning at zero, a triple of ordinary edges with increasing source labels and decreasing successor labels exists exactly when there is a long low run after a high position or a long high run before a later high run. "
                + "The adjacent pair inside the long run supplies the middle edge of the triple.", DescribeRole.Theorem),
            Node("value-shuffle-triple-cutoff", "Exact cutoff for decreasing triples", "avoidsDecreasing_three_valueInterval_iff",
                "In a value shuffle beginning at zero, the successor permutation has a one-line decreasing triple exactly when there is a long low run after a high position, a long high run before a later high run, or both the last label is high and an ordinary high-to-low edge exists. The criteria also apply when one side of the cut is empty.", DescribeRole.Theorem),
            Node("value-shuffle-quadruple-cutoff", "Exact cutoff for decreasing quadruples", "avoidsDecreasing_four_valueInterval_iff",
                "In a value shuffle beginning at zero, the successor permutation has a one-line decreasing quadruple exactly when the last label is high and either of the two long-run conditions holds. The three ordinary edges come from the run condition, and the final edge returns to zero.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
