using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicEligibleGraphDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicEligibleGraph.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An eligible pair joins nontwins with a common neighbor in the complement.",
        H("Connected components of the eligible pair graph"),
        Blocks(
            Entry("adj_iff_mem_extendible", "Edges are the extendible pairs",
                "For a subcubic complement of ambient order at least five, the eligible graph on the support of a complement component joins exactly the pairs in the component’s extendible family at rank two. Singleton viability permits the ordinary zero-forcing criterion by distinguishing sources."),
            Entry("eligible_two_roots", "Two roots cover the eligible graph",
                "If the eligible graph on a component of H has an edge, choose an eligible pair and a common H-neighbor of the pair. The two roots are this common neighbor and the pair endpoint adjacent in H to a vertex that distinguishes the endpoints. The distinguishing vertex shares that endpoint as a common H-neighbor with the first root. The other endpoint distinguishes the first root from the distinguishing vertex, giving an eligible edge incident to the first root. The second root has the original eligible edge. Along a two-edge walk in H, distinct nontwin ends are eligible and a twin inherits its twin's eligible neighbors. Induction gives reachability from one of the two roots for every vertex of the component."),
            Entry("eligible_components_le_two", "At most two eligible components",
                "For any complement graph and any one of its connected components, the eligible graph on that component has at most two connected components if it contains an edge. The connected components are represented by the two roots."))));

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
