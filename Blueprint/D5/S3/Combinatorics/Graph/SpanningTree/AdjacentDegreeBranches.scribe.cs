using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpanningTree;

internal sealed class AdjacentDegreeBranchesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A tight edge divides the rest of the partial tree into branches, each containing a leaf.",
        H("Branches at a tight edge"),
        Blocks(
            Node("card-branchindex-of-tight", "card_branchIndex_of_tight", "Counting the branches",
                "Remove both endpoints of an edge whose tree-degree sum is k + 2. The components are indexed "
                + "by the k incident edges other than the removed edge.",
                DescribeRole.Theorem),
            Node("exists-branch-leaves", "exists_branch_leaves", "Selecting branch leaves",
                "Every component formed by removing the endpoints of a tree edge contains a leaf of the "
                + "original tree. The selected leaves from distinct components are distinct.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
