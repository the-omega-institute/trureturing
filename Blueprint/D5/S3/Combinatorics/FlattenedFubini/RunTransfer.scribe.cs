using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FlattenedFubini;

internal sealed class RunTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FlattenedFubini/RunTransfer";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maximal run paths and word counts", H("Maximal run paths and word counts"),
        Blocks(
            Paragraph(Text("Barrese, Elder, Harris and Simpson, Enumerating flat Fubini rankings, use independent order comparisons within a run and between successive run leaders. For each comparison use either strict increase or weak increase. Runs are the maximal contiguous blocks and leaders are their first letters.")),
            Paragraph(Text("On an alphabet of size m, a row is a forced leader followed by the sorted tail of a specified content vector. A cut follows a strict row at a tie or descent and follows a weak row at a strict descent. The next leader satisfies the independently chosen leader comparison.")),
            Node("pathCoeff_eq_card", "One transferable cardinality identity",
                "Fix an alphabet of size m, a tail bound n and a positive run count k. Let P be a predicate on words implying length at most n, and let Q be a decidable predicate on k rows agreeing with P after concatenation on legal row paths. The finite sum over k leaders and their tail allocations bounded by n, with weight given by the product of the transition and terminal coefficients and filter Q, is the cardinality of P-words with the chosen flattening convention and k maximal runs. The inverse reads the leader and tail counts of every maximal run. Each count is at most the length of the word. Monotonicity reconstructs the tail uniquely."),
            Node("transition_formula", "Equality and descent at a junction",
                "For an allowed leader pair, a strict-run junction has a contribution of degree (1,0) equal to the row coefficient restricted to maximum at most the next leader minus the coefficient restricted to maximum strictly below it. For either run convention the degree (1,1) contribution is the unrestricted coefficient minus the coefficient with maximum at most the next leader. All other contributions vanish. Disallowed leader pairs have coefficient zero."),
            Node("path_degree_eq", "Both run degrees on the same word",
                "For a legal nonempty row path and either choice of tested comparison, the tested run count of the concatenation is one plus the path degree for that test. Repeated letters inside a weak row add strict cuts. At a junction a tie adds a strict cut and a descent adds both cuts.")
        ), []));

    private static DocumentBlock Node(string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create("behs-run-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
