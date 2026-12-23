using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicTriangleDeletionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicTriangleDeletion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Triangle edge multiplicities control the number of edges that can be deleted with reachability preserved.",
        H("Connectivity-preserving triangle deletions"),
        Blocks(
            Entry("triangle_deletions", "At least three deletions per four triangles",
                "Let T be a finite family of triangles in a finite simple graph G. Suppose each nondiagonal edge is contained in at most two members of T. There is a spanning subgraph G′ with the same reachability relation and 4|E(G′)| + 3|T| ≤ 4|E(G)|. An edge contained in exactly one triangle removes that triangle. When every triangle edge is shared, take the three edges of one triangle. Their three partner triangles are distinct. Delete the first edge in the original triangle and the next two in the surviving partners, removing four triangles. Each deletion has an alternate two-edge path at the time it is made."))));

    private static DocumentBlock Entry(string selector, string title, string body) =>
        Describe.Lean(
            DescribeId.Create(selector.Replace('_', '-')),
            DeclarationHandle.Create(Owner + selector),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(body))),
            DescribeRole.Theorem);
}
