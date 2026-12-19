using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility;

internal sealed class TreeLayerGeometryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/fresanfigueroa2026mutualvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A slide in a tree preserves the branch hull and the token counts in the components outside it.",
        H("Geometry of tree visibility layers"),
        Blocks(
            Describe.Lean(DescribeId.Create("layer"), DeclarationHandle.Create(Prefix + "Layer"),
                H("Fixed-cardinality layer"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Induce the original mutual-visibility reconfiguration graph on visible configurations of cardinality k. The layer includes every feasible configuration of that cardinality."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("layer-adj-iff-slide"),
                DeclarationHandle.Create(Prefix + "layer_adj_iff_slide"),
                H("Adjacency in a layer"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An edge replaces one token by a previously unoccupied neighbor in the host. Both configurations consist of the same intersection with one endpoint of the edge added. Equal cardinalities rule out the single-vertex addition or removal in MixedMove."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("layer-component-branch-signature"),
                DeclarationHandle.Create(Prefix + "layer_component_branch_signature"),
                H("The branch signature is invariant"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("In a tree, a branch vertex has tokens in at least three components of its vertex deletion. The branch hull is the union of paths between branch vertices. Configurations in the same layer component have the same branch vertices, the same branch hull and the same token count in every component outside the hull. To prove this, compare occupied branches along each slide and use that visible tokens lie outside the branch hull."))),
                DescribeRole.Theorem),
            Paragraph(Text("When at least three visible tokens are present, the branch hull is nonempty and every component outside it contains at most one token. Every component outside a nonempty connected induced subtree has a unique edge back to it.")))));
}
