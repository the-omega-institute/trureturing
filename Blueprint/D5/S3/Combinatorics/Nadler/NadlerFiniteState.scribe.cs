using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Nadler;

internal sealed class NadlerFiniteStateDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Nadler/NadlerFiniteState.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An effective DFA and exact length counts for finite pattern avoidance.",
        H("Finite-state enumeration with bounded jumps"),
        Blocks(
            Node("automaton", "Construction of the automaton", DescribeRole.Definition,
                "For a jump bound m and any finite forbidden list, construct a deterministic "
                + "automaton over the 2m + 1 letters from −m through m. Boolean tracks encode "
                + "positions by singleton sets and quantify over arbitrary sets. A vertex is "
                + "reachable when every successor-closed set containing the start contains "
                + "that vertex. Products implement conjunction and complementation negates "
                + "acceptance. Projecting a Boolean track uses nondeterministic relabeling "
                + "and the finite subset construction. This construction is independent of n."),
            Node("acceptedWordsEquiv", "Accepted words and permutations",
                DescribeRole.Definition,
                "For every n, the successor encoding is a bijection from the bounded-jump "
                + "permutations of length n that avoid the list to length-n words accepted "
                + "by the constructed automaton. Each forbidden pattern has its own test. "
                + "The empty word is accepted exactly when the empty permutation avoids the "
                + "list. A pattern of length zero occurs in every permutation."),
            Node("count_eq", "Exact accepted-word count", DescribeRole.Theorem,
                "At length zero the suffix count is one at an accepting state and zero "
                + "elsewhere. Each next count sums the previous counts at the successors "
                + "over all alphabet letters. Decomposing a nonempty word by its first "
                + "letter proves that the start-state count equals the number of accepted "
                + "words of that length. The bijection makes this the exact permutation "
                + "count. For the singleton increasing pattern of length k, this counts "
                + "permutations with no increasing subsequence of length k. For positive k, "
                + "this is precisely the condition that the longest length is at most k − 1.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("nadler-2026-bounded-jump-finite-state"),
                    ResolutionKind.Proved)),
            Node("table_binary_bound", "Binary size of the suffix counts",
                DescribeRole.Theorem,
                "Write A = 2m + 1 and Q for the state set. Every count at length t and every "
                + "nonnegative partial sum is at most A to the power t. At lengths at most n "
                + "this fits in 1 + n times (1 + floor(log2 A)) binary digits. After "
                + "precomputing the transition table, the recurrence uses at most "
                + "n times |Q| times A additions with indexed lookup. Using ordinary binary "
                + "addition, two count rows and sequential scans if necessary costs "
                + "O(f(m,F) (n + 1)^2) bit operations, including construction, for a "
                + "computable f. The finite-set table lookup in Lean adds a factor "
                + "depending only on the automaton.")),
        edges:
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Nadler/NadlerSuccessorCode")),
        ]));

    private static DocumentBlock Node(string name, string title, DescribeRole role,
        string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("nadler-finite-state-" + name.Replace('_', '-')
                .ToLowerInvariant()),
            DeclarationHandle.Create(Root + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);
}
