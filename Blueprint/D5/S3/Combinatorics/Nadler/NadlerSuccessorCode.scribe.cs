using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Nadler;

internal sealed class NadlerSuccessorCodeDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Value-indexed codes for bounded-jump pattern-avoiding permutations.",
        H("Successor words for bounded-jump permutations"),
        Blocks(
            Paragraph(Text("Section 9.2 of Nathaniel Nadler's 123-Avoiding Permutations with an "
                + "Adjacency Constraint defines the permutations by avoidance and an absolute "
                + "bound on adjacent differences. The paper uses values from 1 through n. "
                + "Subtracting 1 gives the Lean representation on Fin n and preserves both "
                + "differences and strict order.")),
            Node("Permutations", "Bounded-jump avoiding permutations",
                "A permutation has every adjacent absolute difference at most m. An occurrence "
                + "of a classical pattern is a strictly increasing selection of positions "
                + "with exactly the same pairwise value comparisons as the pattern. Every "
                + "pattern in the finite list is forbidden."),
            Node("ValidCode", "Path and pattern constraints on words",
                "At position x, a nonzero letter d points to position x + d. Zero marks the "
                + "terminal position. A nonempty legal path has one terminal, an in-range "
                + "successor at every nonterminal, and a start that reaches every position. "
                + "The empty word satisfies the path condition. To detect a pattern, select "
                + "distinct vertices in directed path order and compare their natural values."),
            Node("successorCodeEquiv", "Exactly one word for each permutation",
                "Encode each value by its signed displacement to the next value, with zero "
                + "at the last value. Conversely, follow the unique successors from a start "
                + "that reaches every position. The terminal must be visited, and repetition "
                + "before its first visit would prevent reaching it. This traversal recovers "
                + "every vertex exactly once. Its order turns reachability of distinct "
                + "vertices into strict order in the permutation. Thus avoidance is "
                + "preserved in both directions, including for the empty permutation."))));

    private static DocumentBlock Node(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("nadler-successor-" + name.ToLowerInvariant()),
        DeclarationHandle.Create(Root + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
