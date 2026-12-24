using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class BipartiteLadderCollapseDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The neighborhood triangles collapse onto two labeled cycles.",
        H("Free pairs and the two labeled cycles"),
        Blocks(
            Node("cycle-next", "cycleNext", "Successor on the retained edges",
                "Advance one column and keep the bipartition color. A rail step followed by a rung step has precisely this effect."),
            Node("cycle-pair", "cyclePair", "Retained edge",
                "An edge joins a vertex to its same-color successor."),
            Node("cycles", "cycles", "The two cycle complexes",
                "The nonempty faces are precisely the subsets of the same-color successor edges. For n ≥ 5 this gives one n-cycle in each color."),
            Node("collapse", "collapseToCycles", "Elementary free-pair sequence",
                "Each rail-neighbor pair lies in a unique original neighborhood triangle. Removing an earlier pair deletes no other triangle. The sequence removes each pair and its triangle and leaves exactly the same-color successor edges and their vertices."))));

    private static DocumentBlock Node(string id, string declaration, string title, string text) => Describe.Lean(
            DescribeId.Create("ladder-collapse-" + id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);
}
