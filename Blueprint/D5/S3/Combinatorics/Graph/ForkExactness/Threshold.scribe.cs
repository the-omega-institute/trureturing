using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ForkExactness;

internal sealed class ForkExactThresholdDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/ForkExactness/Threshold.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/Graph/ForkExactness/Threshold",
            "Exact fork hosts have at most eight vertices by a checked SAT refutation.", "evidence-not-specified-by-formal-manifest"),
        H("The exact threshold for the five-vertex fork"),
        Blocks(
            Node("fork-nine-claim", "A nine-vertex exact host", "claim",
                "The existence claim ranges over all simple graphs on nine labeled vertices.",
                DescribeRole.Definition),
            Node("fork-exact-nine", "Exclusion at order nine", "result",
                "The 36 variables describe the unordered edges on nine vertices. Each clause in the 2,682-clause core forbids a labeled fork with an additional edge in the host or a labeled complement of the fork with an additional edge in the complementary host. In the latter case reversing inclusion by complementation gives a strict subgraph of the fork. The graph valuation satisfies every clause of the core under exactness. Mathlib's LRAT interface proves the empty clause in Lean."),
            Node("fork-exact-upper-bound", "Exclusion above order eight", "card_le_eight",
                "A finite host of order at least nine has an induced restriction on nine vertices, which would inherit exactness."),
            Node("fork-exact-threshold", "Exact value eight", "exact_threshold",
                "The two disjoint four-cliques attain the upper bound. This settles the five-vertex fork case of Caro, Tuza and Zarb's Open Problem 1. The general tree question remains open.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role = DescribeRole.Theorem) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
        StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
