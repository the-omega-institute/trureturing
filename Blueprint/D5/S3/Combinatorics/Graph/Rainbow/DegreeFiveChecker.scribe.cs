using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Rainbow;

internal sealed class DegreeFiveCheckerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A table checker covers the internal arcs and merge trees cover all legal exterior identifications.",
        H("Certificates for four saturated centres"),
        Blocks(
            Node("table-soundness", "Table-search soundness", "checkTables_sound",
                "For a seed, certificate list, remaining cells, accumulated arcs and an arbitrary table, assume the value of each remaining cell belongs to that cell's choices. If the completed arc list is legal, passes the endpoint test and checkTables accepts, certifies accepts that arc list. Induct on the remaining cells. A nonzero entry from a legal completion cannot fail the local legality test."),
            Node("merge-cover", "Every avoiding completion factors through a child", "avoiding_completion_coarsens_child",
                "A completion keeps the four core vertices separated from all other labels and sends the symbolic arcs to a legal list of realised arcs. If a locally displayed path has no rainbow image, two exterior labels on the path have the same image. Their merge preserves legality and the completion factors through it."),
            Node("tree-soundness", "Merge-tree soundness", "checkTree_sound",
                "For every fuel value, symbolic arc list, certificate tree, vertex type, coloured relation and completion map, acceptance of the tree and a valid completion imply a rainbow four-arc path in the completing relation. Induct on fuel and descend through the legal child forced by an avoiding completion. A leaf excludes avoidance because it has no legal child."),
            Node("checked-seeds", "Every seed is covered", "all_seeds_checked",
                "For every member of the twelve-element seed list, checkTables accepts from the full twelve off-diagonal core positions and the empty arc accumulator using that seed's certificates. Each seed splits into legal three-cell prefixes. The prefix induction joins the checked continuations."))));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
